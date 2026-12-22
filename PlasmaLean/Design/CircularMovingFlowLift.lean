/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowWeight

/-! # Analytic disks of the lifted return and its section density -/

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


theorem section_disks (d : SectionWitness F R z ι)
    (h : IrrationalTorus p R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (pd : 0 < δ)
    {f : ℝ → ℝ} {l : ℝ} (cf : Continuous f) (pl : 0 < l)
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (sub : band f l ⊆ strip d) :
    let S := range (torusMap R z)
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y-target p y‖ ≤ ε ∧
        ‖fderiv ℝ V y-fderiv ℝ (target p) y‖ ≤ ε) →
      ∀ {σ c : ℝ}, (∀ q ∈ band f l, Twists d (back V (2*π)) σ c q) →
      let T := lifted d (back V (2*π))
      (∀ t, (T (t,f t)).2 = f (T (t,f t)).1) →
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
  let L := cthickening 1 (d.chart.R '' K) ∩ {q : Plane | q.2 = f q.1}
  have cr : ContinuousOn d.chart.R K :=
    fun x hx => (chart x (sub (kb hx))).2.2.1.continuousAt.continuousWithinAt
  have cl : IsCompact L := (cp.image_of_continuousOn cr).cthickening.inter_right
    (isClosed_eq continuous_snd (cf.comp continuous_fst))
  have ls : L ⊆ strip d := by
    intro q hq
    apply sub
    change |q.2 - f q.1| < l
    simpa [show q.2 = f q.1 from hq.2] using pl
  obtain ⟨w,N,pw,pn,inv⟩ := inverse_disks (C := d.chart.C) cl
    (fun _ m => (chart _ (ls m)).1) (fun _ m => (chart _ (ls m)).2.1)
  obtain ⟨v,pv,inc⟩ := cp.exists_thickening_subset_open (band_open cf l) kb
  let a := min v (safeRadius r M w)
  have pa : 0 < a := lt_min pv (safeRadius_pos pr pm pw)
  have ar : a ≤ r := (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self pr.le))
  refine ⟨a,max M N,ε,pa,by positivity,pe,?_⟩
  intro V vacV bd σ c tw T fix t ht
  have m : (t,f t) ∈ K := mem_image_of_mem g ht
  obtain ⟨ret,dens,low⟩ := k V vacV bd _ m
  refine ⟨?_,scalar_mono dens ar (le_max_left _ _),ar.trans low⟩
  have hit : T (t,f t) ∈ L :=
    ⟨thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
      ⟨_,mem_image_of_mem d.chart.R m,(tw _ (kb m)).2.1.2.2⟩),fix t⟩
  obtain ⟨D,di,ev⟩ := inv _ hit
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
