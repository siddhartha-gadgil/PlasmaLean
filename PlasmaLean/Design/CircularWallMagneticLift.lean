/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSectionWeight

/-! # A weighted annular return in a regular magnetic section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist

theorem magnetic_lift {C : Plane → Plane} {B : Space → Space} {V : Set Space} {Ω k : ℝ}
    (vac : VacuumField V B) (ac : AnalyticOnNhd ℝ C univ)
    (per : Function.Periodic C ((2*π,0):Plane))
    (nz : ∀ t, 0 < k*(fderiv ℝ C (t,0)).det)
    (tr : ∀ t, Travels V B (2*π) (C (t,0)))
    (eq : ∀ t, back B (2*π) (C (t,0)) = C (t+Ω,0)) :
    ∃ (G : Plane → Plane) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℝ G (flatBand r) ∧
      degree G ∧ (∀ t, G (t,0) = (t+Ω,0)) ∧
      let ρ := sectionWeight C B k
      AnalyticOnNhd ℝ ρ (flatBand r) ∧ (∀ x ∈ flatBand r, 0 < ρ x) ∧
      Function.Periodic ρ ((2*π,0):Plane) ∧
      (∀ x ∈ flatBand r, ρ (G x) * (fderiv ℝ G x).det = ρ x) ∧
      ∀ x ∈ flatBand r, Travels V B (2*π) (C x) ∧ C (G x) = back B (2*π) (C x) := by
  obtain ⟨G,dg,rot,loc⟩ := section_lift per (fun t => ac _ trivial)
    (fun t => right_ne_zero_of_mul (nz t).ne') (fun t => (Persist.local_return vac (tr t)).2.1) eq
  let ρ := sectionWeight C B k
  have pr : Function.Periodic ρ ((2*π,0):Plane) := by
    intro q
    unfold ρ sectionWeight
    rw [per q,← fderiv_comp_add_right,funext per]
  let Q := fun y => Travels V B (2*π) (C y) ∧ C (G y) = back B (2*π) (C y) ∧ 0 < ρ y
  have pq : Function.Periodic Q ((2*π,0):Plane) := by
    intro q
    simp only [Q,dg q,per q,per (G q),pr q]
  have l (t : ℝ) : ∀ᶠ y in 𝓝 ((t,0):Plane), Q y := by
    obtain ⟨m,p⟩ := (ends (tr t)).1
    have a := ac (t,0) trivial
    have aq : AnalyticAt ℝ ρ (t,0) :=
      analyticAt_const.mul (((flux_analytic vac m).comp a).mul (analytic_det a))
    have pos : 0 < ρ (t,0) := by
      unfold ρ sectionWeight
      rw [mul_left_comm]
      exact mul_pos p (nz t)
    exact (a.continuousAt.eventually (Persist.local_return vac (tr t)).1).and
      ((loc t).2.and (aq.continuousAt.eventually (lt_mem_nhds pos)))
  obtain ⟨s,ps,safe⟩ := periodic_band pq l
  obtain ⟨u,pu,ag⟩ := analytic_flat_band dg (fun t => (loc t).1)
  let r := min s u
  have g := ag.mono (flat_mono (min_le_right s u))
  have on := fun x (hx : x ∈ flatBand r) => safe x (flat_mono (min_le_left s u) hx)
  refine ⟨G,r,lt_min ps pu,g,dg,rot,?_,fun x hx => (on x hx).2.2,pr,?_,
    fun x hx => ⟨(on x hx).1,(on x hx).2.1⟩⟩
  · intro x hx
    have a := ac x trivial
    exact analyticAt_const.mul (((flux_analytic vac (ends (on x hx).1).1.1).comp a).mul
      (analytic_det a))
  · intro x hx
    exact section_weight_law vac ac (on x hx).1 (g x hx)
      (((band_open continuous_const r).eventually_mem hx).mono fun y hy => (on y hy).2.1) k

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
