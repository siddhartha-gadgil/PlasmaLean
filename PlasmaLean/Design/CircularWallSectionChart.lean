/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockPath

/-! # A positively oriented analytic section chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


namespace ClockFace
variable (i : ClockFace)

def sectionCurve (t : ℝ) := i.sectionPath t 0

theorem sectionCurve_analytic : AnalyticOnNhd ℝ i.sectionCurve univ := by
  have e : i.sectionCurve = fun t => slice i.R i.z (t,0) := by
    funext t
    simp [sectionCurve,sectionPath,slice]
  rw [e]
  exact fun t _ => (slice_analytic i.ak (t,0) trivial).comp (f := fun u => (u,0)) (analyticAt_id.prod analyticAt_const)

theorem sectionCurve_point (t : ℝ) : point (0,i.sectionCurve t) = i.toTestFace.map (t,0) := by
  simp [sectionCurve,i.section_point]

theorem sectionCurve_period : Function.Periodic i.sectionCurve (2*π) := by
  intro t
  have e := i.emb.periodicTorus.torusMap_add_θ (t,0)
  have a := congrArg (fun v : Space => v 0) e
  have b := congrArg (fun v : Space => v 2) e
  simp [torusMap,cylPoint] at a b
  simp [sectionCurve,sectionPath,a,b]

theorem sectionCurve_regular (t : ℝ) : deriv i.sectionCurve t ≠ 0 := by
  intro e
  have d := (i.sectionCurve_analytic t trivial).differentiableAt.hasDerivAt
  rw [e] at d
  have dp := (point_smooth.differentiable one_ne_zero (0,i.sectionCurve t)).hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_const t (0:ℝ)).prodMk d)
  have dk := (i.ak (t,0) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))
  change HasDerivAt (fun u => point (0,i.sectionCurve u)) _ t at dp
  rw [funext i.sectionCurve_point,show (((0:ℝ),(0:Plane)) : ℝ × Plane) = 0 from rfl,map_zero] at dp
  have eq := i.emb.immersion (t,0) (dk.unique dp |>.trans (map_zero _).symm)
  norm_num at eq

def sectionChart (q : Plane) : Plane :=
  i.sectionCurve q.1 + q.2 • (-(deriv i.sectionCurve q.1).2,(deriv i.sectionCurve q.1).1)

theorem sectionChart_zero (t : ℝ) : i.sectionChart (t,0) = i.sectionPath t 0 := by
  simp [sectionChart,sectionCurve]

theorem sectionChart_period : Function.Periodic i.sectionChart ((2*π,0):Plane) := by
  intro q
  have p : deriv i.sectionCurve (q.1+2*π) = deriv i.sectionCurve q.1 := by
    rw [deriv,deriv,← fderiv_comp_add_right,funext i.sectionCurve_period]
  simp [sectionChart,i.sectionCurve_period q.1,p]

theorem sectionChart_analytic : AnalyticOnNhd ℝ i.sectionChart univ := by
  intro q _
  have h := i.sectionCurve_analytic q.1 trivial
  have j := h.deriv.comp (analyticAt_fst (p := q))
  exact (h.comp analyticAt_fst).add
    (analyticAt_snd.smul ((analyticAt_snd.comp j).neg.prod (analyticAt_fst.comp j)))

theorem sectionChart_det (t : ℝ) : 0 < (fderiv ℝ i.sectionChart (t,0)).det := by
  let v := deriv i.sectionCurve t
  let n : Plane := (-v.2,v.1)
  have cd := (i.sectionChart_analytic (t,0) trivial).differentiableAt.hasFDerivAt
  have a : fderiv ℝ i.sectionChart (t,0) (1,0) = v := by
    have h := cd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))
    change HasDerivAt (fun u => i.sectionChart (u,0)) _ t at h
    rw [funext i.sectionChart_zero] at h
    exact h.deriv.symm
  have b : fderiv ℝ i.sectionChart (t,0) (0,1) = n := by
    have h := cd.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id' (0:ℝ)))
    have l : HasDerivAt (fun s : ℝ => i.sectionCurve t + s • n) n 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const n).const_add (i.sectionCurve t))
    exact h.unique l
  rw [plane_det_formula,a,b]
  have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! h
    exact i.sectionCurve_regular t (Prod.ext h.1 h.2)
  change 0 < v.1*v.1 - -v.2*v.2
  rw [neg_mul,sub_neg_eq_add,← sq,← sq]
  rcases nz with h|h <;> positivity

theorem section_chart : ∃ C : Plane → Plane, Function.Periodic C ((2*π,0):Plane) ∧
    AnalyticOnNhd ℝ C univ ∧ (∀ t, C (t,0) = i.sectionPath t 0) ∧
    ∀ t, 0 < (fderiv ℝ C (t,0)).det :=
  ⟨i.sectionChart,i.sectionChart_period,i.sectionChart_analytic,i.sectionChart_zero,i.sectionChart_det⟩

end ClockFace

end PlasmaLean.Circular.Construction.Flow.Persist
