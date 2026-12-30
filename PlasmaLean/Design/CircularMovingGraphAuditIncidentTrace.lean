/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentDensity

/-! # Compact smooth data extending over the exterior boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit

open scoped ContDiff

structure SmoothTrace (E : Set Space) (φ : Space → ℝ) : Prop where
  smooth : ∃ V, IsOpen V ∧ E ⊆ V ∧ ContDiffOn ℝ ∞ φ V
  compact : ∃ K, IsCompact K ∧ ∀ x ∈ E, x ∉ K → φ x = 0

theorem SmoothTrace.realize {E : Set Space} {φ : Space → ℝ} (c : IsClosed E)
    (h : SmoothTrace E φ) : ∃ g : SmoothPotential, EqOn g.val.val φ E := by
  obtain ⟨V,o,i,f⟩ := h.smooth
  obtain ⟨K,k,a⟩ := h.compact
  have u : IsCompact (K ∩ E) := k.inter_right c
  obtain ⟨δ,pδ,hδ⟩ := u.exists_cthickening_subset_open o (inter_subset_right.trans i)
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) (K ∩ E))
  have subχ : tsupport χ ⊆ cthickening δ (K ∩ E) := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := u.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  have cv : ContDiff ℝ ∞ (χ * φ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ V
    · exact (show ContDiff ℝ ∞ χ by simpa using sm).contDiffAt.mul (f.contDiffAt (o.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun m => hx (hδ (subχ m)))] with y hy
      simp [show χ y = 0 from hy]
  refine ⟨⟨⟨χ * φ,cv.of_le (by simp),comp.mul_right⟩,cv⟩,?_⟩
  intro x hx
  change χ x * φ x = φ x
  by_cases hxk : x ∈ K
  · have t : x ∈ thickening (δ/2) (K ∩ E) :=
      self_subset_thickening (half_pos pδ) _ ⟨hxk,hx⟩
    rw [(one x).mp (thickening_subset_cthickening _ _ t),one_mul]
  · rw [a x hx hxk,mul_zero]

theorem open_exterior (i : CurvedFace) :
    volume.restrict (closure (core i.R i.z))ᶜ = volume.restrict (core i.R i.z)ᶜ := by
  apply Measure.restrict_congr_set
  filter_upwards [core_closure_ae i.emb] with x h
  simp only [Set.mem_compl_iff]
  exact not_congr h

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
