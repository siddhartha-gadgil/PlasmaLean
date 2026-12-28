/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionStatic
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineWall
public import PlasmaLean.Design.CircularMovingGraphWallBeta

/-! # A positive pressure step forces a nonzero magnetic correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory
open PhaseData Axis Forms CoilControl CoilControl.SmoothBoundary
open CurvedFace Frequency MaxwellGroup Metric Stress Vacuum

namespace Obstruction

/-- Equality in volume forces equality of continuous one-sided traces. -/
theorem side_equal {D : Set Space} {x : Space} {F G : Space → Space}
    (op : IsOpen D) (hx : x ∈ closure D) (i : ContinuousAt F x) (j : ContinuousAt G x)
    (e : ∀ᵐ y, y ∈ D → F y = G y) : F x = G x := by
  by_contra ne
  have n : ∀ᶠ y in 𝓝 x, F y - G y ≠ 0 :=
    (i.sub j).eventually_ne (sub_ne_zero.mpr ne)
  obtain ⟨V,s,o,m⟩ := _root_.mem_nhds_iff.mp n
  obtain ⟨y,hy,yd⟩ := mem_closure_iff_nhds.mp hx _ (o.mem_nhds m)
  have pos := (o.inter op).measure_pos volume ⟨y,hy,yd⟩
  apply pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp e)
  intro z hz eq
  exact s hz.1 (sub_eq_zero.mpr (eq hz.2))

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p q β C : ℝ}

theorem correction_ne (a : AtPressure μ p q v H) (hp : 0 < μ) (pq : q < p) :
    ¬ (∀ᵐ x, (v.field H - H) x = 0) := by
  intro eq
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨_,subset_closure a.2.1⟩,v.dom.ci.ne_univ⟩
  have hd := frontier_closure_subset hx
  obtain ⟨r,rfl⟩ := component_frontier
    v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _ hd
  rw [v.dom.oi.frontier_eq] at hd
  have ho := v.nested hd.1
  obtain ⟨Ω,vac,sub,_⟩ := a.2.2.1
  have m : closure (core v.S v.w) ⊆ Ω := v.inside.trans (interior_subset.trans sub)
  have ch := vac.contDiffOn.continuousOn.continuousAt
    (vac.isOpen.mem_nhds (m (subset_closure ho)))
  have left : v.F (torusMap v.R v.z r) = H (torusMap v.R v.z r) := by
    refine side_equal v.dom.oi hd.1 (v.coreVac.contDiffOn.continuousOn.continuousAt
      (v.coreVac.isOpen.mem_nhds (v.dom.first hd.1))) ch ?_
    filter_upwards [eq] with y h hy
    simpa [TraceVacuum.field,hy] using sub_eq_zero.mp h
  have right : v.G (torusMap v.R v.z r) = H (torusMap v.R v.z r) := by
    rw [frontier_eq_closure_inter_closure] at hx
    refine side_equal (v.dom.oo.inter isClosed_closure.isOpen_compl)
      (v.dom.oo.inter_closure ⟨ho,hx.2⟩)
      (v.shellVac.contDiffOn.continuousOn.continuousAt
        (v.shellVac.isOpen.mem_nhds (v.dom.middle ⟨subset_closure ho,hd.2⟩))) ch ?_
    filter_upwards [eq] with y h hy
    have n : y ∉ core v.R v.z := fun m => hy.2 (subset_closure m)
    simpa [TraceVacuum.field,n,hy.1] using sub_eq_zero.mp h
  have e := left.trans right.symm
  rw [v.trace₁,v.trace₂] at e
  have k := smul_right_injective _ a.1.ne' e
  have f := a.2.2.2.1 r
  rw [k] at f
  have pos : 0 < 2 * (μ * (p - q) / l ^ 2) :=
    mul_pos two_pos (div_pos (mul_pos hp (sub_pos.mpr pq)) (pow_pos a.1 2))
  linarith

theorem away_ae (a : WallData v H μ p q β i o U V G W Ψ C) :
    ∀ᵐ x, x ∈ away v := by
  rw [ae_iff]
  simp only [away,ofPred_mem_eq,mem_compl_iff,not_not,← a.first,← a.last]
  exact measure_union_null (graph_range_null ((a.reg.point_smooth i).differentiable (by norm_num)))
    (graph_range_null ((a.reg.point_smooth o).differentiable (by norm_num)))


open MaxwellGroup.Obstruction

/-- A release with a locally vacuum, solenoidal launch and a nonzero pressure
drop cannot keep its magnetic correction fixed. This excludes neither an
evolving equilibrium nor an externally sustained sheet current. -/
theorem no_fixed (a : WallData v H μ p q β i o U V G W Ψ C)
    (hp : 0 < μ) (pq : q < p) {Λ T : ℝ} (pl : 0 < Λ) (pt : 0 < T)
    {u : MaxwellGroup.State} {g : ℝ → MaxwellGroup.State} (c : Integrable g)
    (b : ∀ᵐ z, u z = magnetic (((v.field H-H) ∘ Dilation.back Λ) z))
    (st : ∀ z r, closedBall z r ⊆ Dilation.back Λ ⁻¹' away v → WaveZone.Stationary u z r)
    (d : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence u φ ψ = 0) :
    ¬ ∀ s ∈ Icc (0:ℝ) T,
      forced u g s - Kirchhoff.reverse (forced u g s) = u + u := by
  intro f
  obtain ⟨w,k⟩ := fixed_graph c pt f
  have op : IsOpen (away v) := (v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed.union
    v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed).isOpen_compl
  have m : QuasiMeasurePreserving (Dilation.back Λ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero pl.ne')
  have n : QuasiMeasurePreserving (fun z : Space => Λ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume pl.ne'
  have z := stationary_graph k (op.preimage
    (show Continuous (Dilation.back Λ) by unfold Dilation.back; fun_prop)) (m.ae (away_ae a)) st
  apply correction_ne a.pressure hp pq
  filter_upwards [n.ae (static_magnetic z d b)] with x h
  simpa [Function.comp_apply,Dilation.back,inv_smul_smul₀ pl.ne'] using h

end Obstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
