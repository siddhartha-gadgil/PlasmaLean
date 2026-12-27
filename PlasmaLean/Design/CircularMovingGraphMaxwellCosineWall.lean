/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineRegular

/-! # The magnetic gradient decomposition for the corrected three-region field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical
open MaxwellGroup.Kirchhoff

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

theorem wall_gradients (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    MagneticSheets (v.field H-H) (torusMap v.R v.z) (torusMap v.S v.w) := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  have inc : closure (core v.S v.w) ⊆ Ω := v.inside.trans (interior_subset.trans sub)
  obtain ⟨P,cp,kp,ep⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  obtain ⟨Q,cq,kq,eq⟩ := cut_regular (v.dom.co.inter_right v.dom.oi.isClosed_compl)
    v.shellVac.isOpen v.dom.middle (by norm_num) v.shellVac.contDiffOn
  obtain ⟨R,cr,kr,er⟩ := cut_regular v.dom.co vac.isOpen inc
    (by norm_num) (vac.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
  have c₁ : ContDiff ℝ 1 (P-R) := cp.sub cr
  have c₂ : ContDiff ℝ 1 (Q-R) := cq.sub cr
  have c₃ := v.correction.cy
  have ne : ∀ᵐ x, x ∈ away v := by
    rw [ae_iff]
    simp only [away,ofPred_mem_eq,mem_compl_iff,not_not,← u.first,← u.last]
    exact measure_union_null (graph_range_null ((u.reg.point_smooth i).differentiable (by norm_num)))
      (graph_range_null ((u.reg.point_smooth o).differentiable (by norm_num)))
  have sides : ∀ᵐ x, ∃ Y, v.field H - H =ᶠ[𝓝 x] Y ∧
      (if x ∈ core v.R v.z then Y = P-R else
       if x ∈ core v.S v.w then Y = Q-R else Y = v.correction.Y) := by
    filter_upwards [ne] with x hx
    by_cases a : x ∈ core v.R v.z
    · refine ⟨P-R,?_,by rw [ite_eq_left a]⟩
      filter_upwards [v.dom.oi.mem_nhds a,ep x (subset_closure a),
        er x (subset_closure (v.dom.nested a))] with y hy py ry
      simp [TraceVacuum.field,hy,py,ry]
    have ni : x ∉ closure (core v.R v.z) := fun m =>
      hx (Or.inl (component_frontier v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _
        ⟨m,fun h => a (interior_subset h)⟩))
    by_cases b : x ∈ core v.S v.w
    · refine ⟨Q-R,?_,by rw [ite_eq_right a,ite_eq_left b]⟩
      filter_upwards [v.dom.oo.mem_nhds b,isClosed_closure.isOpen_compl.mem_nhds ni,
        eq x ⟨subset_closure b,a⟩,er x (subset_closure b)] with y hy ny qy ry
      simp [TraceVacuum.field,hy,show y ∉ core v.R v.z from fun m => ny (subset_closure m),qy,ry]
    have no : x ∉ closure (core v.S v.w) := fun m =>
      hx (Or.inr (component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
        ⟨m,fun h => b (interior_subset h)⟩))
    refine ⟨v.correction.Y,?_,by rw [ite_eq_right a,ite_eq_right b]⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with y hy
    have ny : y ∉ core v.S v.w := fun m => hy (subset_closure m)
    rw [stepped_eq,piecewise_eq_of_notMem _ _ _ (mt (@v.dom.nested y) ny),
      piecewise_eq_of_notMem _ _ _ ny]
  obtain ⟨M,pm,m⟩ := directional_cap u.reg i c₁ c₂
  obtain ⟨D,pd,d⟩ := directional_cap u.reg o c₂ c₃
  have sol := (coil_initial v vac sub ej i u.ref.oi Ψ (fun r => congrFun u.first r) u.inner).1
  refine ⟨sol,regular_of_sides c₁ c₂ (kp.sub kr) (kq.sub kr) (exterior_gradient v) sides,
    _,_,?_,M,D,pm,pd,m,d⟩
  intro θ T ct kt
  obtain ⟨a,b⟩ := directional_telescope v.dom.oi v.dom.oo v.dom.nested c₁ c₂ c₃ ct kt θ sides
  have r := directional_gauss u.reg o u.ref.oo (u.ref.dom.nested u.axis) u.ref.dom.co c₂ c₃ ct θ
  have s := directional_gauss u.reg i u.ref.oi u.axis u.ref.dom.ci c₁ c₂ ct θ
  rw [u.outer,u.last] at r
  rw [u.inner,u.first] at s
  exact ⟨a,b.trans (congrArg₂ (· + ·) r s)⟩

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
