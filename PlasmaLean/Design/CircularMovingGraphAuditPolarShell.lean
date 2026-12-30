/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarForm

/-! # Closed angular form on a shell disjoint from the reference circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
open Contract

namespace Polar

theorem on_axis {x : Space} (r : radial x = 0) (z : height x = 0) : x ∈ mirrorAxis := by
  have e : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have d := sub_eq_zero.mp r
    have h := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)
    rw [d,one_pow] at h
    exact h.symm
  change x 2 = 0 at z
  have c := Real.cos_arccos (show -1 ≤ x 0 by nlinarith [sq_nonneg (x 1)])
    (show x 0 ≤ 1 by nlinarith [sq_nonneg (x 1)])
  have s := Real.sin_arccos (x 0)
  rw [show 1 - x 0 ^ 2 = x 1 ^ 2 by linarith,Real.sqrt_sq_eq_abs] at s
  have lo := Real.arccos_nonneg (x 0)
  have up := Real.arccos_le_pi (x 0)
  rcases le_total 0 (x 1) with h|h
  · refine ⟨arccos (x 0),⟨by linarith [pi_pos],up⟩,?_⟩
    rw [abs_of_nonneg h] at s
    ext i
    fin_cases i <;> simp [circle,coordVec,c,s,z]
  refine ⟨-arccos (x 0),⟨by linarith,by linarith [pi_pos]⟩,?_⟩
  rw [abs_of_nonpos h] at s
  ext i
  fin_cases i <;> simp [circle,coordVec,c,s,z]

theorem closed {x : Space} (h : x ∈ domain) (a : x ∉ mirrorAxis) :
    ContDiffAt ℝ 1 field x ∧ fieldCurl field x = 0 := by
  obtain ⟨θ,d⟩ : ∃ θ, den θ x ≠ 0 := by
    by_cases r : radial x = 0
    · exact ⟨π/2,by simpa [den] using fun z => a (on_axis r z)⟩
    exact ⟨0,by simpa [den] using r⟩
  have op : IsOpen domain :=
    isOpen_lt continuous_const (show Continuous (fun y : Space => y 0^2 + y 1^2) by fun_prop)
  obtain ⟨r,z⟩ := regular h
  have c : ContinuousAt (den θ) x :=
    (r.continuousAt.mul continuousAt_const).add (z.continuousAt.mul continuousAt_const)
  have e : field =ᶠ[𝓝 x] _root_.gradient (chart θ) := by
    filter_upwards [op.mem_nhds h,c.eventually_ne d] with y hy py
    rw [field,_root_.gradient,(local_chart hy py).2.fderiv]
  have cc := (local_chart h d).1
  have v : ContDiffAt ℝ 1 (_root_.gradient (chart θ)) x :=
    (toDual ℝ Space).symm.contDiff.contDiffAt.comp x (cc.fderiv_right (by norm_num))
  refine ⟨v.congr_of_eventuallyEq e,?_⟩
  rw [fieldCurl,e.fderiv_eq]
  exact QSLinear.curlOp_fderiv_gradient cc

theorem shell_form {i o : CurvedFace} {l μ p q : ℝ} {U V Z : Set Space}
    (r : ReferenceStack i o l μ p q U V Z) (inside : mirrorAxis ⊆ core i.R i.z) :
    ∃ A : Space → Space, ContDiff ℝ 1 A ∧
      (∀ x ∈ closure (core o.R o.z) \ core i.R i.z, fieldCurl A x = 0) ∧
      EqOn A field (closure (core o.R o.z) \ core i.R i.z) := by
  have op : IsOpen domain :=
    isOpen_lt continuous_const (show Continuous (fun y : Space => y 0^2 + y 1^2) by fun_prop)
  have sub : closure (core o.R o.z) \ core i.R i.z ⊆ domain \ mirrorAxis :=
    fun x hx => ⟨tube_domain (r.thin x hx.1) (le_refl (infDist x mirrorAxis)),
      fun h => hx.2 (inside h)⟩
  obtain ⟨A,c,e⟩ := ExteriorDecay.extend (r.dom.co.diff r.dom.oi).isClosed
    (op.sdiff mirrorAxis_compact.isClosed) sub
    (f := field) (fun _ h => (closed h.1 h.2).1.contDiffWithinAt)
  refine ⟨A,c,?_,fun x h => (e x h).eq_of_nhds⟩
  intro x m
  rw [fieldCurl,(e _ m).fderiv_eq]
  exact (closed (sub m).1 (sub m).2).2

end Polar

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
