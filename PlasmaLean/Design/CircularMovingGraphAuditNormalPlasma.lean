/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPotential
public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Single-valued harmonic gradients in physical units -/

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

theorem Neumann.scale (h : Neumann U F G) (l : ℝ) : Neumann U (l • F) (l • G) := by
  obtain ⟨⟨w,e⟩,v,u,d⟩ := h
  refine ⟨⟨l • w,?_⟩,?_,l • u,?_⟩
  · filter_upwards [Lp.coeFn_smul l w.val,e] with y hy ey
    change (l • w.val : ShellL2 U) y = _
    rw [hy,Pi.smul_apply,ey,← smul_sub,Pi.smul_apply]
  · rw [← smul_sub]
    exact v.smul l
  intro x hx
  change HasFDerivAt (fun y => l • u y) _ x
  convert (d x hx).const_smul l using 1
  ext z
  simp only [Pi.smul_apply,← smul_sub,innerSL_apply_apply,real_inner_smul_left,
    smul_apply,smul_eq_mul]

theorem Deformation.plasma (lift : Deformation i o K L D)
    {l p q : ℝ} (r : ReferenceStack i o l μ p q U V Ω) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) → RegularMove Φ →
      ∀ (a : gradientSpace (core i.R i.z)) (b : gradientSpace (core o.R o.z \ core i.R i.z))
        (S : Set Space) (P Q : Space → Space), closure (Φ '' core o.R o.z) ⊆ interior S →
        PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (i.X + a.val)) P →
        PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (i.Y + b.val)) Q →
        ∀ s : ℝ, Neumann (Φ '' core i.R i.z) (l • i.X) (l • P) ∧
          Neumann (Φ '' (core o.R o.z \ core i.R i.z))
            ((1+s) • l • i.Y) ((1+s) • l • Q) := by
  have sub : closure (core o.R o.z \ core i.R i.z) ⊆ V :=
    Subset.trans (b := closure (core o.R o.z) \ core i.R i.z)
      (closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩)
        (isClosed_closure.sdiff r.dom.oi)) r.dom.middle
  filter_upwards [lift.neumann r.dom.oi.measurableSet r.vi r.dom.first,
      lift.neumann (r.dom.oo.measurableSet.diff r.dom.oi.measurableSet) r.vg sub]
    with x hn hg Φ e h a b S P Q inc hp hq s
  have cov := subset_closure.trans inc
  exact ⟨(hn Φ e h a S P ((image_mono r.dom.nested).trans cov) hp).scale l,
    ((hg Φ e h b S Q ((image_mono sdiff_subset).trans cov) hq).scale l).scale (1+s)⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
