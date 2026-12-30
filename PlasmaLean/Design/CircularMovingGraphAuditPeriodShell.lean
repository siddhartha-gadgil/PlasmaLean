/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodCell

/-! # Calibrated periods of a common pair of displaced normal sheets -/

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
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

open AmbientShift

theorem scalar_period (M : Plane → Space) (J : Space → Space) (r t : ℝ) :
    Stress.meridional M (r • J) t = r * Stress.meridional M J t := by
  simp only [Stress.meridional,Pi.smul_apply,real_inner_smul_left,
    intervalIntegral.integral_const_mul]

variable {U V Ω S : Set Space} {F G H P Q : Space → Space} {Φ : Space ≃ₜ Space}

omit [CompactSpace ↥K] in
theorem normal_periods (base : Base i o U V K F G H)
    (r : RegularMove Φ) (a : gradientSpace (core i.R i.z))
    (b : gradientSpace (core o.R o.z \ core i.R i.z))
    (u : PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P)
    (v : PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) Q)
    (cp : closure (Φ '' core o.R o.z) ⊆ interior S)
    {s ζ σ I : ℝ}
    (z : Stress.ZeroPeriod i.toTestFace.map (l • F))
    (cal₁ : ∀ φ, σ * Stress.meridional i.toTestFace.map (l • G) φ = μ*I)
    (cal₂ : ∀ φ, ζ * Stress.meridional o.toTestFace.map (l • G) φ = μ*I) :
    Stress.ZeroPeriod (movedPoint Φ i) (l • P) ∧
    (∀ φ, σ * Stress.meridional (movedPoint Φ i) (l • (1+s) • Q) φ = (1+s)*μ*I) ∧
    (∀ φ, ζ * Stress.meridional (movedPoint Φ o) (l • (1+s) • Q) φ = (1+s)*μ*I) := by
  have sm := base.dom.oo.measurableSet.diff base.dom.oi.measurableSet
  have : IsFiniteMeasure (volume.restrict (core i.R i.z)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt base.dom.ci.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (core o.R o.z \ core i.R i.z)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (sdiff_subset.trans subset_closure)).trans_lt base.dom.co.measure_lt_top⟩
  obtain ⟨Y,ou,su,cu⟩ := base.cf.regular
  obtain ⟨Z,ov,sv,cv⟩ := base.cg.regular
  obtain ⟨ai,ao⟩ := shell_sides i o base.oi base.oo base.nest
  have mi : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq base.oi]
    exact subset_union_right
  have mo : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq base.oo]
    exact subset_union_right
  have off (j : CurvedFace) : range j.toTestFace.map ⊆ (core j.R j.z)ᶜ :=
    fun _ h m => pathComponentIn_subset m h
  have inn := mi.trans (base.nest.trans subset_closure)
  have ii := subset_inter mi (inn.trans base.inside)
  have io : range i.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
    fun _ m => ⟨⟨inn m,off i m⟩,base.inside (inn m)⟩
  have oi' : range o.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
    fun _ m => ⟨⟨mo m,fun h => off o m (base.dom.nested h)⟩,base.inside (mo m)⟩
  have si := (edge_inside i base.oi Φ).trans ((closure_mono (image_mono base.dom.nested)).trans cp)
  have so := (edge_inside o base.oo Φ).trans cp
  have s₁ := pull_period (has_side i base.oi) base.dom.oi.measurableSet r a u si ou
    (ii.trans su) (cu.of_le (by norm_num))
  have s₂ := pull_period ai sm r b v si ov (io.trans sv) (cv.of_le (by norm_num))
  have s₃ := pull_period ao sm r b v so ov (oi'.trans sv) (cv.of_le (by norm_num))
  refine ⟨fun t => (scalar_period _ _ _ _).trans ?_,fun t => ?_,fun t => ?_⟩
  · rw [s₁,← scalar_period]
    exact z _
  · rw [scalar_period,scalar_period,s₂,← mul_assoc,show (1+s)*μ*I = (1+s)*(μ*I) by ring,← cal₁ t,scalar_period]; ring
  · rw [scalar_period,scalar_period,s₃,← mul_assoc,show (1+s)*μ*I = (1+s)*(μ*I) by ring,← cal₂ t,scalar_period]; ring
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
