/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorLift
public import PlasmaLean.Design.CircularPersistData

/-! # Uniform bounds on graph images for nearby vacuum returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

private theorem compact_tube {α X : Type*} [MetricSpace X] {l : Filter α}
    {P : α → X → Prop} {K : Set X} (cp : IsCompact K)
    (ev : ∀ a ∈ K, ∀ᶠ z in l ×ˢ 𝓝 a, P z.1 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ x ∈ K, ∀ y, dist y x ≤ δ → P i y := by
  suffices h : ∃ S : Set X, IsOpen S ∧ K ⊆ S ∧ ∀ᶠ i in l, ∀ a ∈ S, P i a by
    obtain ⟨S,o,s,h⟩ := h
    obtain ⟨δ,pδ,sub⟩ := cp.exists_cthickening_subset_open o s
    refine ⟨δ,pδ,h.mono fun i hi x hx y hy => hi y (sub ?_)⟩
    exact mem_cthickening_of_dist_le _ _ _ _ hx hy
  apply cp.induction_on (p := fun A => ∃ S : Set X, IsOpen S ∧ A ⊆ S ∧
    ∀ᶠ i in l, ∀ a ∈ S, P i a)
  · exact ⟨∅,isOpen_empty,Subset.rfl,Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro A B sub ⟨S,o,s,h⟩
    exact ⟨S,o,sub.trans s,h⟩
  · rintro A B ⟨S,o,s,h⟩ ⟨T,u,t,k⟩
    refine ⟨S ∪ T,o.union u,union_subset_union s t,?_⟩
    filter_upwards [h,k] with i hi ki a ha
    exact ha.elim (hi a) (ki a)
  · intro a ha
    obtain ⟨p,hp,q,hq,pq⟩ := eventually_prod_iff.mp (ev a ha)
    obtain ⟨S,s,o,m⟩ := _root_.mem_nhds_iff.mp hq
    exact ⟨S,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),S,o,Subset.rfl,
      hp.mono fun _ h _ k => pq h (s k)⟩

namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)

def lift (B : Space → Space) := lifted s.d (back B (2*π))

theorem cone_near (vac : VacuumField domain (target p)) {Y : ℝ → Plane}
    (cy : ContDiff ℝ 1 Y) (my : ∀ t, Y t ∈ strip s.d)
    (launch : ∀ t, s.d.chart.C (Y t) ∈ range s.d.Z)
    (rot : ∀ t, s.d.chart.R (Y t) = Y (t+s.d.Ω))
    (pos : ∀ t, 0 < (deriv Y t).1) {r : ℝ} (pr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ B in fields (target p) s.region,
      ∀ t ∈ Icc (0:ℝ) (2*π), ∀ q v : Plane, dist q (Y t) ≤ δ → dist v (deriv Y t) ≤ δ →
        q ∈ band s.f r ∧ s.lift B q ∈ band s.f r ∧ 0 < (fderiv ℝ (s.lift B) q v).1 := by
  let J := fun t => (Y t,deriv Y t)
  let P := fun B (w : Plane × Plane) =>
    w.1 ∈ band s.f r ∧ s.lift B w.1 ∈ band s.f r ∧ 0 < (fderiv ℝ (s.lift B) w.1 w.2).1
  have cJ : Continuous J := cy.continuous.prodMk (cy.continuous_deriv le_rfl)
  have mem (t) : Y t ∈ band s.f r := by
    have e := (profile s.d s.rad s.pf s.eq s.ins).2 _ (my t) (launch t)
    simp [band,e,pr]
  have ev (w) (hw : w ∈ J '' Icc (0:ℝ) (2*π)) :
      ∀ᶠ z in fields (target p) s.region ×ˢ 𝓝 w, P z.1 z.2 := by
    obtain ⟨t,_,rfl⟩ := hw
    have out : s.d.chart.R (Y t) ∈ strip s.d := by rw [rot]; exact my _
    obtain ⟨val,der⟩ := return_lift_c1 s.d s.tor s.launch vac isOpen_thickening
      (self_subset_thickening s.pd _) (my t) out (launch t)
    let l := fields (target p) s.region ×ˢ 𝓝 (J t)
    have u : Tendsto (fun z => z.2.1) l (𝓝 (Y t)) := continuousAt_fst.tendsto.comp tendsto_snd
    have v : Tendsto (fun z => z.2.2) l (𝓝 (deriv Y t)) := continuousAt_snd.tendsto.comp tendsto_snd
    have pair : Tendsto (fun z => (z.1,z.2.1)) l (fields (target p) s.region ×ˢ 𝓝 (Y t)) :=
      tendsto_fst.prodMk u
    have apply : Continuous (fun z : (Plane →L[ℝ] Plane) × Plane => (z.1 z.2).1) := by fun_prop
    have cv := apply.continuousAt.tendsto.comp ((der.comp pair).prodMk_nhds v)
    have strong : 0 < (fderiv ℝ s.d.chart.R (Y t) (deriv Y t)).1 := by
      obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
      have k := ((chart _ (my t)).2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (cy.differentiable one_ne_zero t).hasDerivAt).deriv
      rw [show s.d.chart.R ∘ Y = fun u => Y (u+s.d.Ω) from funext rot,deriv_comp_add_const] at k
      rw [← k]
      exact pos _
    have inter := band_open s.af.continuous r
    have m : s.d.chart.R (Y t) ∈ band s.f r := by rw [rot]; exact mem _
    exact (u.eventually (inter.mem_nhds (mem t))).and
      (((val.comp pair).eventually (inter.mem_nhds m)).and (cv.eventually (lt_mem_nhds strong)))
  obtain ⟨δ,pδ,h⟩ := compact_tube (P := P) (isCompact_Icc.image cJ) ev
  refine ⟨δ,pδ,?_⟩
  filter_upwards [h] with B hb t ht q v hq hv
  exact hb _ (mem_image_of_mem J ht) (q,v) (by rw [Prod.dist_eq]; exact max_le hq hv)

private theorem all_angles {P : ℝ → Prop} (p : Function.Periodic P (2*π))
    (h : ∀ t ∈ Icc (0:ℝ) (2*π), P t) (t : ℝ) : P t := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  rw [← p.sub_zsmul_eq n (x := t)]
  exact h _ (Ico_subset_Icc_self hn)

theorem uniform_hit (vac : VacuumField domain (target p)) {Y : ℝ → Plane}
    (cy : ContDiff ℝ 1 Y) (my : ∀ t, Y t ∈ strip s.d)
    (launch : ∀ t, s.d.chart.C (Y t) ∈ range s.d.Z)
    (rot : ∀ t, s.d.chart.R (Y t) = Y (t+s.d.Ω))
    (pos : ∀ t, 0 < (deriv Y t).1) {a : ℝ} (la : s.Launched a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ B in fields (target p) s.region,
      ReturnDisk B a → s.Dynamics B →
      ∀ Z : ℝ → Plane, ContDiff ℝ 2 Z → (∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane)) →
        (∀ t, 0 < deriv (fun u => (Z u).1) t) →
        (∀ t, dist (Z t) (Y t) ≤ δ ∧ dist (deriv Z t) (deriv Y t) ≤ δ) →
        (∀ t, Z t ∈ band s.f s.r) ∧ ∃ t u, s.lift B (Z t) = Z u := by
  obtain ⟨r,pr,le,maps⟩ := la.2
  obtain ⟨δ,pδ,ev⟩ := s.cone_near vac cy my launch rot pos pr
  refine ⟨δ,pδ,?_⟩
  filter_upwards [ev] with B hb disk dyn Z cz dz pz near
  let W := s.lift B ∘ Z
  have dw (t) : W (t+2*π) = W t + ((2*π,0):Plane) := by
    rw [show W = s.lift B ∘ Z from rfl,Function.comp_apply,dz]
    exact dyn.2.2.1 _
  have fixed (t) (ht : t ∈ Icc (0:ℝ) (2*π)) :=
    hb t ht _ _ (near t).1 (near t).2
  have images : ∀ t, Z t ∈ band s.f r ∧ W t ∈ band s.f r := by
    apply all_angles
    · intro t
      simp [dz,dw,band,s.pf (Z t).1,s.pf (W t).1]
    exact fun t ht => ⟨(fixed t ht).1,(fixed t ht).2.1⟩
  have big (t) : Z t ∈ band s.f s.r :=
    lt_of_lt_of_le (show |(Z t).2-s.f (Z t).1| < r from (images t).1) le
  refine ⟨big,s.disk_intersection disk dyn le maps cz dz (fun t => (images t).1) pz
    (fun t => (images t).2) ?_⟩
  change ∀ t, 0 < deriv (fun u => (W u).1) t
  apply all_angles
  · intro t
    change (0 < deriv (fun u => (W u).1) (t + 2*π)) = (0 < deriv (fun u => (W u).1) t)
    rw [deriv,deriv,← fderiv_comp_add_right]
    simp only [dw,Prod.fst_add,fderiv_add_const]
  intro t ht
  have d := (dyn.2.2.2.1 _ (big t)).2.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (cz.differentiable (by norm_num) t).hasDerivAt
  have k := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t d
  exact k.deriv.symm ▸ (fixed t ht).2.2

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
