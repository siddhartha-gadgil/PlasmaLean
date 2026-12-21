/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellJet

/-! # Uniform control of the suspended value and derivative on a compact square -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

abbrev Errors := ℝ × Plane × Plane

def chartJet (G : ℝ × Plane → Space) (k : ℤ) (Y : ℝ → Plane) (e : Errors) (q : Plane) :=
  let t := labelLin k e.1 q
  let u := (q.2,Y t + e.2.1)
  (G u,(fderiv ℝ G u).comp (tangentLin k e.1 (deriv Y t + e.2.2)))

theorem jet_cont {G : ℝ × Plane → Space} {k : ℤ} {Y : ℝ → Plane} {Ω : ℝ} {q : Plane}
    (cy : ContDiff ℝ 1 Y) (cg : ContDiffAt ℝ 1 G (q.2,Y (labelLin k Ω q))) :
    ContinuousAt (fun p : Errors × Plane => chartJet G k Y p.1 p.2) ((Ω,0,0),q) := by
  let t := fun p : Errors × Plane => labelLin k p.1.1 p.2
  let u := fun p : Errors × Plane => (p.2.2,Y (t p) + p.1.2.1)
  have ct : Continuous t := by unfold t labelLin; fun_prop
  have cu : Continuous u := continuous_snd.snd.prodMk
    ((cy.continuous.comp ct).add continuous_fst.snd.fst)
  have cg' : ContDiffAt ℝ 1 G (u ((Ω,0,0),q)) := by simpa [u,t] using cg
  have cv := (tangent_cont k).comp (continuous_fst.fst.prodMk
    (((cy.continuous_deriv le_rfl).comp ct).add continuous_fst.snd.snd))
  exact (cg'.continuousAt.comp cu.continuousAt).prodMk
    (((cg'.continuousAt_fderiv one_ne_zero).comp cu.continuousAt).clm_comp cv.continuousAt)

theorem jet_uniform {G : ℝ × Plane → Space} {k : ℤ} {Y : ℝ → Plane} {Ω δ : ℝ} {A : Set Plane}
    (cy : ContDiff ℝ 1 Y) (cp : IsCompact A)
    (cg : ∀ q ∈ A, ContDiffAt ℝ 1 G (q.2,Y (labelLin k Ω q))) (pd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : Errors, dist e (Ω,0,0) < ε → ∀ q ∈ A,
      dist (chartJet G k Y e q) (chartJet G k Y (Ω,0,0) q) < δ := by
  apply Metric.eventually_nhds_iff.mp
  apply cp.eventually_forall_of_forall_eventually
  intro q hq
  have a := jet_cont cy (cg q hq)
  have b := a.comp (f := fun p : Errors × Plane => (((Ω,0,0) : Errors),p.2))
    (x := (((Ω,0,0) : Errors),q)) (continuousAt_const.prodMk continuousAt_snd)
  exact (a.dist b).eventually (gt_mem_nhds (by simpa using pd))

end Persist

end PlasmaLean.Circular.Construction.Flow
