/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMagnetic

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Vacuum Stress PhaseData Forms CoilControl Metric
open scoped Classical

variable {l : ℝ} {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B D E : AnglePoint → Space} (v : TraceVacuum l j A B D E)
    {H : Space → Space} {W : Set Space}

theorem stepped_eq (H : Space → Space) :
    v.field H - H = (core v.R v.z).piecewise (v.F-H)
      ((core v.S v.w).piecewise (v.G-H) v.correction.Y) := by
  funext x
  by_cases i : x ∈ core v.R v.z
  · simp [TraceVacuum.field,i]
  by_cases o : x ∈ core v.S v.w <;> simp [TraceVacuum.field,i,o]

theorem weak_step (vac : VacuumField W H) (sub : K ⊆ W) (ej : j = jet K n H)
    (inner : range (torusMap v.R v.z) ⊆ W) :
    WeakSolenoidal univ (v.field H-H) := by
  have b : closure (core v.S v.w) ⊆ W := v.inside.trans (interior_subset.trans sub)
  have dom : StackDomains v.R v.z v.S v.w (v.U ∩ W) (v.V ∩ W) univ :=
    { v.dom with
      first := fun x hx => ⟨v.dom.first hx,b (subset_closure (v.nested hx))⟩
      middle := fun x hx => ⟨v.dom.middle hx,b hx.1⟩
      inside := fun x hx => by
        have h := v.dom.inside hx
        have m := inner hx
        exact ⟨⟨h.1,m⟩,⟨h.2,m⟩⟩
      outside := fun x hx => ⟨⟨(v.dom.outside hx).1, sub (v.dom.outside hx).2⟩,mem_univ _⟩ }
  rw [stepped_eq,← union_univ (core v.S v.w)]
  have f : ContDiffOn ℝ 1 H W := vac.contDiffOn.of_le (by norm_num)
  refine weak_stack_side dom (v.coreVac.isOpen.inter vac.isOpen)
    (v.shellVac.isOpen.inter vac.isOpen) isOpen_univ
    ((v.coreVac.contDiffOn.mono inter_subset_left).sub (f.mono inter_subset_right))
    ((v.shellVac.contDiffOn.mono inter_subset_left).sub (f.mono inter_subset_right))
    v.correction.cy.contDiffOn ?_ ?_ ?_ ?_ ?_
  · intro x h
    have a := dom.first (subset_closure h)
    rw [fieldDiv,fderiv_sub (v.coreVac.contDiffOn.differentiableOn one_ne_zero |>.differentiableAt
      (v.coreVac.isOpen.mem_nhds a.1))
      ((f.contDiffAt (vac.isOpen.mem_nhds a.2)).differentiableAt one_ne_zero),divOp_sub,
      ← fieldDiv,← fieldDiv,v.coreVac.div_eq_zero x h,vac.div_eq_zero x a.2,sub_zero]
  · intro x h
    have a := dom.middle (show x ∈ closure (core v.S v.w) \ core v.R v.z from
      ⟨subset_closure h.1,fun t => h.2 (subset_closure t)⟩)
    rw [fieldDiv,fderiv_sub ((v.shellVac.contDiffOn.contDiffAt (v.shellVac.isOpen.mem_nhds a.1)).differentiableAt one_ne_zero)
      ((f.contDiffAt (vac.isOpen.mem_nhds a.2)).differentiableAt one_ne_zero),divOp_sub,
      ← fieldDiv,← fieldDiv,v.shellVac.div_eq_zero x h,vac.div_eq_zero x a.2,sub_zero]
  · exact fun x h => v.correction.harm x (fun y => h.2 (subset_closure y))
  · intro y
    obtain ⟨a,ha⟩ := v.tangent₁ y
    obtain ⟨b,hb⟩ := v.tangent₂ y
    exact ⟨a-b,by rw [map_sub,ha,hb,Pi.sub_apply,Pi.sub_apply,v.trace₁,v.trace₂]; abel⟩
  intro y
  obtain ⟨a,ha⟩ := v.tangent₃ y
  obtain ⟨d,hd⟩ := v.tangent₄ y
  have e := v.trace₄ y
  have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  rw [ev] at e
  exact ⟨a-d,by rw [map_sub,ha,hd,Pi.sub_apply,v.trace₃,← e]; abel⟩

theorem local_mem {T U : Set Space} {G : Space → Space} (cp : IsCompact (closure T))
    (op : IsOpen U) (inc : closure T ⊆ U) (c : ContDiffOn ℝ 1 G U) :
    MemLp G 2 (volume.restrict T) := by
  obtain ⟨F,cf,k,e⟩ := CurvedFace.cut_regular cp op inc (by norm_num) c
  have m : MemLp F 2 volume := cf.continuous.memLp_of_hasCompactSupport k
  apply (m.restrict T).ae_eq
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_closure (s:=T))
    (ae_restrict_mem isClosed_closure.measurableSet)] with x b
  exact (e x b).self_of_nhds

theorem step_mem (vac : VacuumField W H) (sub : K ⊆ W) :
    MemLp (v.field H-H) 2 volume := by
  have b : closure (core v.S v.w) ⊆ W := v.inside.trans (interior_subset.trans sub)
  have f : ContDiffOn ℝ 1 H W := vac.contDiffOn.of_le (by norm_num)
  rw [stepped_eq]
  apply MemLp.piecewise v.dom.oi.measurableSet.nullMeasurableSet
  · exact local_mem v.dom.ci (v.coreVac.isOpen.inter vac.isOpen)
      (fun x hx => ⟨v.dom.first hx,b (subset_closure (v.nested hx))⟩)
      ((v.coreVac.contDiffOn.mono inter_subset_left).sub (f.mono inter_subset_right))
  apply MemLp.piecewise v.dom.oo.measurableSet.nullMeasurableSet
  · rw [Measure.restrict_restrict v.dom.oo.measurableSet]
    have t : closure (core v.S v.w ∩ (core v.R v.z)ᶜ) ⊆ closure (core v.S v.w) \ core v.R v.z :=
      closure_minimal (fun x hx => ⟨subset_closure hx.1,hx.2⟩) (isClosed_closure.sdiff v.dom.oi)
    exact local_mem (v.dom.co.of_isClosed_subset isClosed_closure (t.trans sdiff_subset))
      (v.shellVac.isOpen.inter vac.isOpen) (fun x hx => ⟨v.dom.middle (t hx),b (t hx).1⟩)
      ((v.shellVac.contDiffOn.mono inter_subset_left).sub (f.mono inter_subset_right))
  exact v.finite.mono_measure (Measure.restrict_mono subset_rfl Measure.restrict_le_self)

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
