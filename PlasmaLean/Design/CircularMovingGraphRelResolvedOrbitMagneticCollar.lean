/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticLevel

/-! # Magnetic collars with smooth level and Lorentz correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}
namespace Magnetic

theorem smooth_correction {V : Set Space} {h : Space → ℝ}
    (v : IsOpen V) (m : ContDiffOn ℝ ∞ B V) (b : ∀ x ∈ V, B x ≠ 0)
    (a : ∀ x ∈ V, AnalyticAt ℝ h x) {x : Space} (k : x ∈ V) :
    ContDiffAt ℝ ∞ (corrector B (gradient h)) x := by
  have d : ContDiffOn ℝ ∞ (gradient h) V := fun z i =>
    (((InnerProductSpace.toDual ℝ Space).symm.contDiff.contDiffAt).comp z
      (a z i).fderiv.contDiffAt).contDiffWithinAt
  have u := (contDiffOn_cross m d).contDiffAt (v.mem_nhds k)
  have j := (m.contDiffAt (v.mem_nhds k)).norm_sq ℝ
  have p : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (b x k))
  exact (j.inv p).smul u

theorem smooth_collar (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) (f : FieldTorus B R Z ι) (u : IsOpen U)
    (m : ContDiffOn ℝ ∞ B U) (s : range (Forms.torusMap R Z) ⊆ U) :
    ∃ k : Collar B, Smooth k ∧ Follows k U (range (Forms.torusMap R Z)) := by
  obtain ⟨h,c,z,o⟩ := analytic_defining e a w
  let V := (U ∩ interior {x | B x ≠ 0}) ∩ (near_level (Forms.torusMap R Z) h ∩ {x | AnalyticAt ℝ h x})
  have j : IsOpen V := (u.inter isOpen_interior).inter (isOpen_interior.inter (isOpen_analyticAt ℝ h))
  have inc : V ⊆ U := fun _ t => t.1.1
  have n : ∀ x ∈ V, B x ≠ 0 := fun _ t => interior_subset t.1.2
  have i : range (Forms.torusMap R Z) ⊆ V := by
    intro x p
    exact ⟨⟨s p,mem_interior_iff_mem_nhds.mpr
      ((m.continuousOn.continuousAt (u.mem_nhds (s p))).eventually_ne
        (magnetic_nonzero e f x p))⟩,o p⟩
  obtain ⟨δ,p,k⟩ := e.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open j i
  have m₀ := m
  have m : ContDiffOn ℝ 1 B V := (m.mono inc).of_le (by simp)
  have v : V ⊆ near_level (Forms.torusMap R Z) h := fun _ t => t.2.1
  have a₀ : ∀ x ∈ V, AnalyticAt ℝ h x := fun _ t => t.2.2
  let K := Forms.torusMap R Z
  let D := thickening δ (range K)
  have s : closure D ⊆ cthickening δ (range K) :=
    closure_minimal (thickening_subset_cthickening ..) isClosed_cthickening
  have d := (e.periodicTorus.isCompact_range_torusMap.cthickening).of_isClosed_subset
    isClosed_closure s
  have b := s.trans k
  have u : range K ⊆ D := self_subset_thickening p _
  obtain ⟨A,pa,C,pc,g⟩ := corrector_bounds d j b m n c
  obtain ⟨G,pg,r⟩ := tangential_bound d j b m n c (u.trans subset_closure) (b.trans v) (magnetic_normal e f c z)
  let q : Collar B := ⟨D,h,gradient h,δ,A,C,G,p,pa,pc,pg,isOpen_thickening,c.continuous.continuousOn,
    at_edge (b.trans v),m.continuousOn.mono (subset_closure.trans b),
    fun _ x => n _ (b (subset_closure x)),
    fun x _ => (c.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt,
    fun _ x => (regular_corrector j m n c (b (subset_closure x))).differentiableAt one_ne_zero,
    fun _ x => (g _ (subset_closure x)).1,fun _ x => (g _ (subset_closure x)).2,
    fun _ x => r _ (subset_closure x)⟩
  refine ⟨q,?_,?_,d,b.trans inc,level_strip e (b.trans v)⟩
  · have sub : D ⊆ V := subset_closure.trans b
    exact ⟨fun x i => (a₀ x (sub i)).contDiffAt,fun x i => smooth_correction j (m₀.mono inc) n a₀ (sub i)⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨u (mem_range_self x),z x⟩


end Magnetic

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
