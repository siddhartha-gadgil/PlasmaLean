/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowWeight
public import PlasmaLean.Design.CircularMovingGraphInteriorLift

/-! # Uniform complex disks without assuming an invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open SectionDisk

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    {K : Set Plane} {δ : ℝ}


private theorem compact_disk_ev {α : Type*} {l : Filter α} {P : α → Plane → Prop}
    (cp : IsCompact K) (ev : ∀ a ∈ K, ∀ᶠ z in l ×ˢ 𝓝 a, P z.1 z.2) :
    ∀ᶠ i in l, ∀ a ∈ K, P i a := by
  apply cp.induction_on (p := fun S => ∀ᶠ i in l, ∀ a ∈ S, P i a)
  · exact Eventually.of_forall fun _ _ h => h.elim
  · exact fun _ _ sub h => h.mono fun _ e _ ha => e _ (sub ha)
  · intro A B h k
    filter_upwards [h,k] with i hi ki a ha
    exact ha.elim (hi a) (ki a)
  · intro a ha
    obtain ⟨p,hp,q,hq,pq⟩ := eventually_prod_iff.mp (ev a ha)
    exact ⟨{x | q x},mem_nhdsWithin_of_mem_nhds hq,hp.mono fun _ h _ k => pq h k⟩


theorem profile_image (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ : ℝ} (pr : 0 < ρ)
    (pf : Function.Periodic f (2*π)) (eq : range (fun u => d.chart.C (u,f u)) = range d.Z)
    (ins : band f ρ ⊆ strip d) (x : ℝ) : d.chart.R (x,f x) ∈ strip d := by
  obtain ⟨τ,s,r,E,g,inside,act,_,ran⟩ := lifted_graph d
  have a := (profile d pr pf eq ins).2 _ (inside (g.H.symm x))
    (ran ▸ mem_range_self (f := d.chart.C ∘ g.X) (g.H.symm x))
  have e : (x,f x) = g.X (g.H.symm x) := by
    have z : (g.X (g.H.symm x)).1 = x := g.H.apply_symm_apply x
    rw [z] at a
    exact Prod.ext z.symm a.symm
  rw [e,act]
  exact inside _

theorem perturbed_disks (d : SectionWitness F R z ι)
    (h : IrrationalTorus p R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (pd : 0 < δ)
    {f : ℝ → ℝ} {l : ℝ} (cf : Continuous f) (pl : 0 < l) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (sub : band f l ⊆ strip d) :
    let S := range (torusMap R z)
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ V in fields (target p) (thickening δ S),
      ∀ {σ c : ℝ}, (∀ q ∈ band f l, Twists d (back V (2*π)) σ c q) →
      let T := lifted d (back V (2*π))
      ∀ t ∈ Icc (0:ℝ) (2*π), HolDisk T (t,f t) r M ∧
        HolScalar (area d V) (t,f t) r M ∧ r ≤ area d V (t,f t) := by
  intro S
  let g := fun t => (t,f t)
  let K := g '' Icc (0:ℝ) (2*π)
  have cp : IsCompact K := isCompact_Icc.image (continuous_id.prodMk cf)
  have ne : K.Nonempty := ⟨_,mem_image_of_mem g (left_mem_Icc.mpr two_pi_pos.le)⟩
  have kb : K ⊆ band f l := by
    rintro _ ⟨t,_,rfl⟩
    simpa [band,g] using pl
  have launch : MapsTo d.chart.C K (range d.Z) := by
    rw [← eq]; rintro _ ⟨t,_,rfl⟩; exact ⟨t,rfl⟩
  obtain ⟨r,M,ε,pr,pm,pe,k⟩ := chart_weight d h inside vac pd cp ne (kb.trans sub) launch
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have cr : ContinuousOn d.chart.R K :=
    fun x hx => (chart x (sub (kb hx))).2.2.1.continuousAt.continuousWithinAt
  have out : MapsTo d.chart.R K (strip d) := by
    rintro _ ⟨t,_,rfl⟩
    exact profile_image d pl pf eq sub t
  obtain ⟨b,pb,ls⟩ := (cp.image_of_continuousOn cr).exists_cthickening_subset_open
    (strip_open d) (mapsTo_iff_image_subset.mp out)
  have cl := (cp.image_of_continuousOn cr).cthickening (r := b)
  have stay : ∀ᶠ V in fields (target p) (thickening δ S), ∀ q ∈ K,
      lifted d (back V (2*π)) q ∈ thickening b (d.chart.R '' K) := by
    apply compact_disk_ev cp
    intro q hq
    have lim := (return_lift_c1 d h inside vac isOpen_thickening (self_subset_thickening pd _)
      (sub (kb hq)) (out hq) (launch hq)).1
    exact lim.eventually (isOpen_thickening.mem_nhds
      (self_subset_thickening pb _ (mem_image_of_mem d.chart.R hq)))
  obtain ⟨w,N,pw,pn,inv⟩ := inverse_disks (C := d.chart.C) cl
    (fun _ m => (chart _ (ls m)).1) (fun _ m => (chart _ (ls m)).2.1)
  obtain ⟨v,pv,inc⟩ := cp.exists_thickening_subset_open (band_open cf l) kb
  let a := min v (safeRadius r M w)
  have pa : 0 < a := lt_min pv (safeRadius_pos pr pm pw)
  have ar : a ≤ r := (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self pr.le))
  refine ⟨a,max M N,pa,by positivity,?_⟩
  have close : ∀ᶠ V in fields (target p) (thickening δ S), ∀ y ∈ thickening δ S,
      ‖V y-target p y‖ ≤ ε ∧ ‖fderiv ℝ V y-fderiv ℝ (target p) y‖ ≤ ε :=
    ⟨ε,pe,fun _ _ bd y hy => by
      simpa only [dist_eq_norm] using And.intro (bd y hy).1.le (bd y hy).2.le⟩
  filter_upwards [fields_vac,close,stay] with V vacV bd image
  intro σ c tw T t ht
  have m : (t,f t) ∈ K := mem_image_of_mem g ht
  obtain ⟨ret,dens,low⟩ := k V vacV bd _ m
  refine ⟨?_,scalar_mono dens ar (le_max_left _ _),ar.trans low⟩
  obtain ⟨D,di,ev⟩ := inv _ (thickening_subset_cthickening _ _ (image _ m))
  have iden : ∀ᶠ q in 𝓝 (t,f t), d.chart.C (T q) = (back V (2*π) ∘ d.chart.C) q :=
    ((band_open cf l).eventually_mem (kb m)).mono fun q hq => (tw q hq).2.1.2.1
  rw [iden.self_of_nhds] at di
  have aT : AnalyticOnNhd ℝ T (ball (t,f t) a) := fun q hq =>
    (tw q (inc (mem_thickening_iff.mpr ⟨_,m,(mem_ball.mp hq).trans_le (min_le_left _ _)⟩))).2.2.1
  apply disk_congr (disk_mono (disk_comp ret pr pm di) (min_le_right _ _) (le_max_right _ _)) pa aT
  filter_upwards [iden,(aT _ (mem_ball_self pa)).continuousAt.eventually ev] with q e u
  exact (congrArg D e.symm).trans u

end Persist
end PlasmaLean.Circular.Construction.Flow
