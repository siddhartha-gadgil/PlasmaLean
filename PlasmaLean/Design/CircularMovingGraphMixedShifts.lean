/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedContinuity

/-! # Commuting angular translations with one radial profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace CurvedFace

variable (i : CurvedFace)

private theorem common_identification {p q : Plane} (eq : i.toTestFace.map p = i.toTestFace.map q)
    (r : ℝ) (v : Plane) : i.tube (r,p+v) = i.tube (r,q+v) := by
  obtain ⟨m,n,rfl⟩ := i.emb.injective p q eq
  let d : Plane := (2*π*m,2*π*n)
  have per (z) : i.toTestFace.map (z+d) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  change i.tube (r,p+v) = i.tube (r,p+d+v)
  rw [add_right_comm p d v]
  simp only [tube,ray,per,i.per d per]

private def commonPatch (a : ℝ) := {x : Space | ∃ D : Space → BoxPoint,
  AnalyticAt ℝ D x ∧ ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y}

private theorem commonPatch_contains {a : ℝ} (pa : 0 < a) :
    range i.toTestFace.map ⊆ interior (i.commonPatch a) := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [tube,ray] using left.self_of_nhds
  have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
  exact ⟨D,hx,hm⟩

/-- Realize both independent angular generators by a single radial bump profile.
The action is fixed on the prescribed closed obstacle. -/
theorem commuting_shifts {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ P Q : AmbientShift, P.Translates i (1,0) ∧ Q.Translates i (0,1) ∧
      (∀ t u x, P.move t (Q.move u x) = Q.move u (P.move t x)) ∧
      (∀ t x, x ∈ K → P.move t x = x) ∧ (∀ t x, x ∈ K → Q.move t x = x) := by
  classical
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  have inc : range i.toTestFace.map ⊆ Kᶜ ∩ interior (i.commonPatch a) :=
    subset_inter (disjoint_left.mp off.symm) (i.commonPatch_contains pa)
  obtain ⟨b,pb,near⟩ := i.small_strip (ck.isOpen_compl.inter isOpen_interior) inc
  let d := min (a/2) b
  have pd : 0 < d := lt_min (half_pos pa) pb
  have da : d < a := (min_le_left _ _).trans_lt (half_lt_self pa)
  have db : d ≤ b := min_le_right _ _
  let L := i.tube '' cellBand d
  have cp : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have sub : L ⊆ Kᶜ ∩ interior (i.commonPatch a) := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact near r ((abs_le.mpr hr).trans db) q
  let χ : ContDiffBump (0:ℝ) := ⟨d/2,d,half_pos pd,half_lt_self pd⟩
  have get (e : Plane) : ∃ P : AmbientShift,
      (∀ t x, x ∉ L → P.move t x = x) ∧
      ∀ t r, |r| ≤ d → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+(t * χ r) • e) := by
    let T := fun (t : ℝ) (p : BoxPoint) => i.tube (p.1,p.2+(t * χ p.1) • e)
    let Has := fun x => ∃ p : BoxPoint, |p.1| < a ∧ i.tube p = x
    let F := fun (t : ℝ) (x : Space) => if h : Has x then T t h.choose else x
    have ev (t : ℝ) (p : BoxPoint) (hp : |p.1| < a) : F t (i.tube p) = T t p := by
      have h : Has (i.tube p) := ⟨p,hp,rfl⟩
      rw [show F t (i.tube p) = T t h.choose by simp [F,h]]
      obtain ⟨hr,hq⟩ := sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2
      unfold T
      rw [hr]
      exact i.common_identification hq _ _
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
      · obtain ⟨D,an,localD⟩ := (show x ∈ i.commonPatch a from interior_subset (sub hx).2)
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
    exact ⟨⟨F,smooth,zero,add,L,cp,fixed⟩,fixed,fun t r hr q => ev t (r,q) (hr.trans_lt da)⟩
  obtain ⟨P,fp,hp⟩ := get (1,0)
  obtain ⟨Q,fq,hq⟩ := get (0,1)
  have c0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ,(half_pos pd).le])
  have rd : |(0:ℝ)| ≤ d := by simpa using pd.le
  have out (x) (hx : x ∈ K) : x ∉ L := fun h => (sub h).1 hx
  refine ⟨P,Q,?_,?_,?_,fun t x hx => fp t x (out x hx),fun t x hx => fq t x (out x hx)⟩
  · intro t q
    simpa [tube,ray,c0] using hp t 0 rd q
  · intro t q
    simpa [tube,ray,c0] using hq t 0 rd q
  intro t u x
  by_cases hx : x ∈ L
  · obtain ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩ := hx
    have m : |r| ≤ d := abs_le.mpr hr
    rw [hq u r m,hp t r m,hp t r m,hq u r m,add_right_comm q]
  rw [fq u x hx,fp t x hx,fq u x hx]

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
