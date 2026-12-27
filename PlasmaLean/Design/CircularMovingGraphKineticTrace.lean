/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphKineticMap

/-! # Zero kinetic mass forces zero normal displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

namespace Dilation

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (hc : ContinuousOn H K)

private theorem vanish_closure {D U : Set Space} {F : Space → Space}
    (m : MemLp F 2 (volume.restrict D)) (cf : Continuous F) (z : m.toLp F = 0)
    (op : IsOpen U) (sub : U ⊆ D) : EqOn F 0 (closure U) := by
  have ae : F =ᵐ[volume.restrict D] 0 :=
    m.coeFn_toLp.symm.trans ((Lp.ext_iff.mp z).trans (Lp.coeFn_zero _ _ _))
  exact (Measure.eqOn_open_of_ae_eq (μ := volume)
    (ae_restrict_of_ae_restrict_of_subset sub ae) op cf.continuousOn
    continuous_zero.continuousOn).closure cf continuous_zero

/-- The kinetic kernel can contain exterior variations, but it has zero
normal trace at each plasma interface in the closure of the inner region. -/
theorem kinetic_trace {L : ℝ} (pl : 0 < L)
    (si : range (Forms.torusMap v.R v.z) ⊆ closure (core v.R v.z))
    (so : range (Forms.torusMap v.S v.w) ⊆ closure (core v.S v.w))
    (u : motions v H N M hc) (z : kineticMap v H N M hc L u = 0) :
    u.val.1 = 0 ∧ u.val.2.1 = 0 := by
  have adm : Admissible v H N M u.val := u.property
  rw [kineticMap,LinearMap.smul_apply] at z
  have e := (smul_eq_zero.mp z).resolve_left (ne_of_gt (by positivity))
  have a : (first_mem v H N M hc u).toLp _ = 0 :=
    congrArg (fun w : KineticSpace v => w.fst) e
  have b : (second_mem v H N M hc u).toLp _ = 0 :=
    congrArg (fun w : KineticSpace v => w.snd) e
  have iv := vanish_closure _ adm.cv.continuous a v.dom.oi (Subset.rfl)
  have ov := vanish_closure _ adm.cw.continuous b
    (v.dom.oo.inter (isClosed_closure (s := core v.R v.z)).isOpen_compl)
    (fun _ hx => ⟨hx.1,fun hy => hx.2 (subset_closure hy)⟩)
  constructor
  · funext r
    rw [← adm.pi r, iv (si (mem_range_self r)),Pi.zero_apply,inner_zero_left,Pi.zero_apply]
  · funext r
    have off : Forms.torusMap v.S v.w r ∈ (closure (core v.R v.z))ᶜ :=
      fun h => pathComponentIn_subset (v.nested h) (mem_range_self r)
    have m := isClosed_closure.isOpen_compl.closure_inter ⟨so (mem_range_self r),off⟩
    rw [← adm.po r, ov m,Pi.zero_apply,inner_zero_left,Pi.zero_apply]

/-- The closure hypotheses follow from the moved charts and domains. -/
theorem kinetic_trace_moved {L : ℝ} (pl : 0 < L) {Ψ : Space ≃ₜ Space} {i o : CurvedFace}
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (mi : ∀ r, Ψ (i.toTestFace.map r) = Forms.torusMap v.R v.z r)
    (mo : ∀ r, Ψ (o.toTestFace.map r) = Forms.torusMap v.S v.w r)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (u : motions v H N M hc) (z : kineticMap v H N M hc L u = 0) :
    u.val.1 = 0 ∧ u.val.2.1 = 0 := by
  refine kinetic_trace v H N M hc pl ?_ ?_ u z
  · rw [← ei,← Ψ.image_closure,i.closure_core_eq oi]
    rintro _ ⟨q,rfl⟩
    exact ⟨_,Or.inr (mem_range_self q),mi q⟩
  · rw [← eo,← Ψ.image_closure,o.closure_core_eq oo]
    rintro _ ⟨q,rfl⟩
    exact ⟨_,Or.inr (mem_range_self q),mo q⟩

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
