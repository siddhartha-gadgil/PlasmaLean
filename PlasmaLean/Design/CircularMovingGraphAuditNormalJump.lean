/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPiola

/-! # Distributional jump conditions on transported nested tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.QSRank
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable {Φ : Space ≃ₜ Space} {Ω : Set Space} {μ : ℝ}

theorem moved_jump (d : StackDomains i.R i.z o.R o.z U V K) (oo : o.Outward (core o.R o.z))
    (h : RegularMove Φ) (op : IsOpen Ω) (inside : closure (Φ '' core o.R o.z) ⊆ Ω)
    (ca : ContDiffOn ℝ 1 F univ) (cb : ContDiffOn ℝ 1 G univ)
    (cc : ContDiffOn ℝ 1 H Ω)
    (da : ∀ x ∈ Φ '' core i.R i.z, fieldDiv F x = 0)
    (db : ∀ x ∈ Φ '' core o.R o.z \ closure (Φ '' core i.R i.z), fieldDiv G x = 0)
    (dc : ∀ x ∈ Ω \ closure (Φ '' core o.R o.z), fieldDiv H x = 0)
    (ji : ∀ y, ∃ v, fderiv ℝ (movedPoint Φ i) y v = F (movedPoint Φ i y) - G (movedPoint Φ i y))
    (jo : ∀ y, ∃ v, fderiv ℝ (movedPoint Φ o) y v = G (movedPoint Φ o y) - H (movedPoint Φ o y)) :
    WeakSolenoidal Ω (PeriodAudit.field (Φ '' core i.R i.z) (Φ '' core o.R o.z) F G H) := by
  apply solenoidal h
  have eq : fluxPull Φ (PeriodAudit.field (Φ '' core i.R i.z) (Φ '' core o.R o.z) F G H) =
      (core i.R i.z).piecewise (fluxPull Φ F)
        ((core o.R o.z).piecewise (fluxPull Φ G) (fluxPull Φ H)) := by
    funext x
    simp only [PeriodAudit.field,fluxPull,piecewise,Φ.injective.mem_set_image]
    split_ifs <;> rfl
  have cov : closure (core o.R o.z) ⊆ Φ ⁻¹' Ω := by
    rw [← Φ.image_closure] at inside
    exact image_subset_iff.mp inside
  have rng : range o.toTestFace.map ⊆ Φ ⁻¹' Ω := by
    apply Subset.trans _ cov
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have dom : StackDomains i.R i.z o.R o.z univ univ (Φ ⁻¹' Ω) :=
    ⟨d.inner,d.outer,d.oi,d.oo,d.ci,d.co,d.nested,subset_univ _,subset_univ _,
      subset_inter (subset_univ _) (subset_univ _),subset_inter (subset_univ _) rng⟩
  obtain ⟨fa,za⟩ := flux_divergence (h.smooth.of_le (by norm_num)) h.invert (contDiffOn_univ.mp ca)
  obtain ⟨fb,zb⟩ := flux_divergence (h.smooth.of_le (by norm_num)) h.invert (contDiffOn_univ.mp cb)
  obtain ⟨fc,zc⟩ := flux_on h op cc
  rw [eq,← union_eq_self_of_subset_left (subset_closure.trans cov)]
  refine weak_stack_side dom isOpen_univ isOpen_univ (op.preimage Φ.continuous)
    fa.contDiffOn fb.contDiffOn fc ?_ ?_ ?_
    (fun y => pull_jump h i y (ji y)) (fun y => pull_jump h o y (jo y))
  · intro x hx
    rw [za,da _ (mem_image_of_mem Φ hx),mul_zero]
  · intro x hx
    have n : Φ x ∉ closure (Φ '' core i.R i.z) := by
      rw [← Φ.image_closure,Φ.injective.mem_set_image]
      exact hx.2
    rw [zb,db _ ⟨mem_image_of_mem Φ hx.1,n⟩,mul_zero]
  · intro x hx
    have n : Φ x ∉ closure (Φ '' core o.R o.z) := by
      rw [← Φ.image_closure,Φ.injective.mem_set_image]
      exact hx.2
    rw [zc x hx.1,dc _ ⟨hx.1,n⟩,mul_zero]

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
