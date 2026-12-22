/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowInverse

/-! # Common lower margins and analytic disks for the section density -/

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

theorem chart_weight (d : SectionWitness F R z ι)
    (h : IrrationalTorus p R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (pd : 0 < δ)
    (cp : IsCompact K) (ne : K.Nonempty) (inc : K ⊆ strip d) (launch : MapsTo d.chart.C K (range d.Z)) :
    let S := range (torusMap R z)
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y-target p y‖ ≤ ε ∧
        ‖fderiv ℝ V y-fderiv ℝ (target p) y‖ ≤ ε) →
      ∀ x ∈ K, HolDisk (back V (2*π) ∘ d.chart.C) x r M ∧
        HolScalar (area d V) x r M ∧ r ≤ area d V x := by
  intro S
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have ac : AnalyticOnNhd ℝ d.chart.C K := fun y hy => (chart y (inc hy)).1
  have base (x) (hx : x ∈ K) :
      point (0,d.chart.C x) ∈ S ∧ 0 < fluxWeight (target p) (d.chart.C x) := by
    obtain ⟨u,e⟩ := launch hx
    have b := orbit d h inside u 0 (show (0:ℝ) ∈ Icc (-(2*π)) (2*π) from
      ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩)
    rw [(seed_path F (inside u)).1,e] at b
    exact b
  let J := fun x => orient d * (fderiv ℝ d.chart.C x).det
  have aj : AnalyticOnNhd ℝ J K := fun x hx => analyticAt_const.mul (analytic_det (ac x hx))
  have lo (x) (hx : x ∈ K) := area_regular d vac (inc hx) (h.in_domain (base x hx).1) (base x hx).2
  obtain ⟨u,hu,m⟩ := cp.exists_isMinOn ne (f := area d (target p))
    (fun x hx => (lo x hx).1.continuousAt.continuousWithinAt)
  let a := area d (target p) u
  have pa : 0 < a := (lo u hu).2
  obtain ⟨s,A,ps,pA,c⟩ := collect cp (fun x r M => HolDisk d.chart.C x r M)
    (fun _ _ _ _ _ => disk_mono) (fun x hx => disk_near (ac x hx))
  obtain ⟨t,B,pt,pB,j⟩ := collect cp (fun x r M => HolScalar J x r M)
    (fun _ _ _ _ _ => scalar_mono) (fun x hx => scalar_near (aj x hx))
  obtain ⟨r,M,ε,pr,pm,pe,k⟩ := section_back d h inside vac pd
  let l := safeRadius s A r
  have pl : 0 < l := safeRadius_pos ps pA pr
  let R := min l (min t (a/2))
  have rl : R ≤ l := min_le_left _ _
  have rt : R ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨R,max M (B*M),min ε (a/2/B),by unfold R; positivity,by positivity,by positivity,?_⟩
  intro V v small x hx
  obtain ⟨ret,flux⟩ := k V v (fun y hy => ⟨(small y hy).1.trans (min_le_left _ _),
    (small y hy).2.trans (min_le_left _ _)⟩) _ (launch hx)
  obtain ⟨H,ah,bh,eh⟩ := j x hx
  refine ⟨disk_mono (disk_comp (c _ hx) ps pA ret) rl (le_max_left _ _),?_,?_⟩
  · obtain ⟨G,ag,bg,eg⟩ := scalar_comp (c _ hx) ps pA flux
    refine ⟨H*G,fun z hz => (ah _ (ball_subset_ball rt hz)).mul
      (ag _ (ball_subset_ball rl hz)),?_,?_⟩
    · intro z hz
      rw [Pi.mul_apply,norm_mul]
      exact (mul_le_mul (bh _ (ball_subset_ball rt hz)) (bg _ (ball_subset_ball rl hz))
        (norm_nonneg _) pB.le).trans (le_max_right _ _)
    intro y hy
    rw [Pi.mul_apply,eh _ (ball_subset_ball rt hy),eg _ (ball_subset_ball rl hy)]
    simp only [area,J,Function.comp_apply,Complex.ofReal_mul]
    ring
  have jx := bh (embedPoint x) (mem_ball_self pt)
  rw [eh _ (mem_ball_self pt),Complex.norm_real,Real.norm_eq_abs] at jx
  have lf : |fluxWeight V (d.chart.C x)-fluxWeight (target p) (d.chart.C x)| ≤ a/2/B := by
    let q := point (0,d.chart.C x)
    have diff := (PiLp.norm_apply_le (V q-target p q) 1).trans
      ((small q (self_subset_thickening pd S (base x hx).1)).1.trans (min_le_right _ _))
    simpa [q,fluxWeight,angular] using diff
  have e : |area d V x-area d (target p) x| ≤ a/2 := by
    rw [show area d V x-area d (target p) x =
      J x*(fluxWeight V (d.chart.C x)-fluxWeight (target p) (d.chart.C x)) by unfold J area; ring,
      abs_mul]
    exact (mul_le_mul_of_nonneg_right jx (abs_nonneg _)).trans ((le_div_iff₀' pB).mp lf)
  have ra : R ≤ a/2 := (min_le_right _ _).trans (min_le_right _ _)
  have le : a ≤ area d (target p) x := m hx
  linarith [(abs_le.mp e).1]

end Persist
end PlasmaLean.Circular.Construction.Flow
