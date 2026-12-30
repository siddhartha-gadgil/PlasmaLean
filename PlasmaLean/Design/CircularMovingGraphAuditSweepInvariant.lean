/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepRadius

/-! # Exact return action for a single transported loop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {a : ℝ} {B : Space → Space}

/-- The only transported points needed for section action are the points of
the loop. No return map on its filled disk is required. -/
theorem Window.invariant (d : Window B a)
    {Y : ℝ → Plane} (cy : ContDiff ℝ 2 Y) (per : Function.Periodic Y (2*π))
    (launch : ∀ t, Y t ∈ ball (0:Plane) a)
    (journey : ∀ t, Travels {x | infDist x mirrorAxis < a} B (2*π) (Y t)) :
    action (fun z => A B (0,z)) (back B (2*π) ∘ Y) =
    action (fun z => A B (0,z)) Y := by
  let V := {x | infDist x mirrorAxis < a}
  let J := Travels V B (2*π)
  have all (z) (h : J z) := show Travels V B (2*π) z from h
  unfold Travels at all
  choose! X hx using all
  let t (q : Plane) := turn q.2
  let M (q : Plane) : Cyl := (t q,X (Y q.1) (t q))
  have ct : ContDiff ℝ 2 t := by unfold t turn; fun_prop
  have cj (q : Plane) : J (Y q.1) := journey _
  have cyq (q : Plane) : ContDiffAt ℝ 2 M q := by
    have f : ∀ᶠ y in 𝓝 (Y q.1), X y 0 = y ∧ Picard.Tracks (speedOf B) (X y) (-(2*π)) (2*π) := by
      filter_upwards [travels_open two_pi_pos.le d.vac (journey q.1)] with z hz
      refine ⟨(hx z hz).1,fun s hs => ?_⟩
      obtain ⟨dv,ev,pv⟩ := (hx z hz).2.2 s hs
      exact ⟨dv,speed_analytic d.vac ev pv⟩
    have yz : ContDiffAt ℝ 2 (fun p : Plane => Y p.1) q :=
      cy.contDiffAt.comp q contDiffAt_fst
    exact ct.contDiffAt.prodMk (clocked two_pi_pos f rfl (fun x => range_turn x.2) ct.contDiffAt yz)
  have ix : Icc (0:ℝ) (2*π) ⊆ Icc (-(2*π)) (2*π) := Icc_subset_Icc_left
    (neg_nonpos.mpr two_pi_pos.le)
  have ins : MapsTo M cell (tube a) := by
    intro q _
    obtain ⟨st,_,hy⟩ := hx _ (cj q)
    exact d.path (launch _) st (fun z hz => (hy z (ix hz)).1.continuousAt.continuousWithinAt)
      (fun z hz => (hy z (ix hz)).2.1) (range_turn q.2)
  have pos (q : Plane) : 0 < rho B (M q) :=
    ((hx _ (cj q)).2.2 (t q) (ix (range_turn q.2))).2.2
  have dt (q : Plane) (_ : q ∈ cell) : (fderiv ℝ M q (1,0)).1 = 0 := by
    have df := ((cyq q).differentiableAt (by norm_num)).hasFDerivAt.fst
    have ds := df.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact ds.unique (hasDerivAt_const q.1 (turn q.2))
  have pd : Function.Periodic M ((2*π,0):Plane) := by intro q; simp [M,t,per q.1]
  have first : (fun z => (M (z,0)).2) = Y := by
    funext z
    simp only [M,t,first_turn]
    exact (hx _ (journey z)).1
  have last : (fun z => (M (z,1)).2) = back B (2*π) ∘ Y := by
    funext z
    simp only [M,t,last_turn]
    exact (hx _ (journey z)).2.1.symm
  have sl (q : Plane) (_ : q ∈ cell) : ∃ s : ℝ, fderiv ℝ M q (0,1) =
      (s,s • speedOf B (M q).1 (M q).2) := by
    have dd := ((cyq q).differentiableAt (by norm_num)).hasFDerivAt
    have dl := dd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    have de : DifferentiableAt ℝ turn q.2 := by unfold turn; fun_prop
    have dx := ((hx _ (cj q)).2.2 (t q) (ix (range_turn q.2))).1
    refine ⟨deriv turn q.2,?_⟩
    have du : HasDerivAt (X (Y q.1)) (speedOf B (turn q.2) (X (Y q.1) (turn q.2))) (turn q.2) := dx
    exact dl.unique (de.hasDerivAt.prodMk (du.scomp q.2 de.hasDerivAt))
  have e := sweep d (fun q _ => cyq q) ins dt pd (fun _ => first_turn)
    (fun _ => last_turn) sl (fun q _ => pos q)
  rwa [first,last] at e

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
