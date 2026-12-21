/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularInteriorGraph

/-! # One analytic germ propagates around the entire invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace InvariantGraph

variable {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)

theorem translate {x : ℝ} (a : AnalyticAt ℝ g.X x) (k : ℤ) :
    AnalyticAt ℝ g.X (x + k • (2*π)) := by
  have p : Function.Periodic (fun t => g.H t - t) (2*π) := by
    intro t
    simp only [g.degree,add_sub_add_right_eq_sub]
  let f := fun t => t - k • (2*π)
  have af : AnalyticAt ℝ f (x + k • (2*π)) := analyticAt_id.sub analyticAt_const
  have h := a.comp_of_eq af (by simp [f])
  apply (h.add (show AnalyticAt ℝ (fun _ : ℝ => (k • (2*π), (0:ℝ))) _ from analyticAt_const)).congr
  exact Eventually.of_forall fun t => by
    have eq : g.H (f t) - f t = g.H t - t := p.sub_zsmul_eq k
    change (g.H (f t) + k • (2*π), r + g.V (f t) + 0) = (g.H t,r + g.V t)
    unfold f at *
    rw [g.periodic.sub_zsmul_eq k,add_zero]
    congr 1
    linarith

theorem propagate (h : CircleInput τ s r E) {x : ℝ} (a : AnalyticAt ℝ g.X x) :
    AnalyticOnNhd ℝ g.X univ := by
  obtain ⟨ht,hs,hf,_,_,ae,_⟩ := h
  let Ω := shift τ s r
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) :=
    denseRange_zsmul_iff_nsmul.mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr (hf.irrational_shift ht hs))
  have next (u : ℝ) (au : AnalyticAt ℝ g.X u) : AnalyticAt ℝ g.X (u+Ω) := by
    have atT : AnalyticAt ℝ (twistStep τ s E) (g.X u) := by
      have ah := (ae _ ⟨trivial,g.interior hf u⟩).contDiffAt (n := ⊤)
      apply ContDiffAt.analyticAt
      unfold twistStep
      fun_prop
    have sub : AnalyticAt ℝ (fun t => t - Ω) (u+Ω) := analyticAt_id.sub analyticAt_const
    apply ((atT.comp au).comp_of_eq sub (by simp)).congr
    exact Eventually.of_forall fun t => by
      change twistStep τ s E (g.X (t-Ω)) = g.X t
      exact (g.equation (t-Ω)).trans (congrArg g.X (sub_add_cancel t Ω))
  intro t _
  let U := {u : ℝ | AnalyticAt ℝ g.X (t-u)}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact (continuous_const.sub continuous_id).continuousAt.eventually
      (show AnalyticAt ℝ g.X (t-u) from hu).eventually_analyticAt
  have ou : IsOpen ((fun v : ℝ => (v : AddCircle (2*π))) '' U) :=
    QuotientAddGroup.isOpenMap_coe U op
  have mem : t-x ∈ U := by change AnalyticAt ℝ g.X (t-(t-x)); rwa [sub_sub_cancel]
  obtain ⟨n,u,hu,ex⟩ := hd.exists_mem_open ou ⟨_,t-x,mem,rfl⟩
  change (u : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at ex
  rw [← AddCircle.coe_nsmul] at ex
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp ex)
  have iter (m : ℕ) : AnalyticAt ℝ g.X (t-u + m • Ω) := by
    induction m with
    | zero => simpa using (show AnalyticAt ℝ g.X (t-u) from hu)
    | succ m ih => rw [succ_nsmul,← add_assoc]; exact next _ ih
  have last := g.translate (iter n) k
  rwa [show t-u+n • Ω + k • (2*π) = t by rw [hk]; abel] at last

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow
