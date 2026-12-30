/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodShell

/-! # Vacuum and one-sided regularity on three physical regions -/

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

variable {U V Ω S : Set Space} {F G H P Q : Space → Space} {Φ : Space ≃ₜ Space}

structure Three (i o : CurvedFace) (Φ : Space ≃ₜ Space) (Ω : Set Space)
    (P Q Y : Space → Space) : Prop where
  first : SideVacuum univ (Φ '' core i.R i.z) P
  middle : SideVacuum univ ((Φ '' core o.R o.z) \ closure (Φ '' core i.R i.z)) Q
  last : SideVacuum Ω (Ω \ closure (Φ '' core o.R o.z)) Y

omit [CompactSpace ↥K] in
theorem three (base : Base i o U V K F G H) {A B Y : Space → Space}
    (u : PhysicalRegion (Φ '' core i.R i.z) S A P)
    (v : PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S B Q)
    (cp : closure (Φ '' core o.R o.z) ⊆ interior S)
    (vac : VacuumField Ω Y) (a : HarmonicSide (Φ '' core o.R o.z)ᶜ) (l s : ℝ) :
    Three i o Φ Ω (l • P) (l • (1+s) • Q) (Y + a.Y) := by
  have oi := Φ.isOpenMap _ base.dom.oi
  have oo := Φ.isOpenMap _ base.dom.oo
  have st : Φ '' core o.R o.z ⊆ interior S := subset_closure.trans cp
  have g := (u.vacuum.mono oi (subset_inter (interior_maximal (Subset.refl _) oi)
    ((image_mono base.dom.nested).trans st))).smul l
  have os := oo.sdiff (isClosed_closure (s := Φ '' core i.R i.z))
  have sub : (Φ '' core o.R o.z) \ closure (Φ '' core i.R i.z) ⊆
      Φ '' (core o.R o.z \ core i.R i.z) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
    exact ⟨x,⟨hx,fun m => hx' (subset_closure (mem_image_of_mem _ m))⟩,rfl⟩
  have w := ((v.vacuum.mono os (subset_inter (interior_maximal sub os)
    (sdiff_subset.trans st))).smul (1+s)).smul l
  have oe := vac.isOpen.sdiff (isClosed_closure (s := Φ '' core o.R o.z))
  have z := (vac.mono oe sdiff_subset).add (a.vacuum oe fun _ h t => h.2 (subset_closure t))
  have dp : ContDiff ℝ 1 (l • P) :=
    (contDiff_const (c := l)).smul (u.regular.of_le (by decide))
  have dq : ContDiff ℝ 1 (l • (1+s) • Q) :=
    (contDiff_const (c := l)).smul ((contDiff_const (c := (1+s))).smul
      (v.regular.of_le (by decide)))
  exact ⟨⟨isOpen_univ,dp.contDiffOn,g.div_eq_zero,g.curl_eq_zero⟩,
    ⟨isOpen_univ,dq.contDiffOn,w.div_eq_zero,w.curl_eq_zero⟩,
    ⟨vac.isOpen,(vac.contDiffOn.of_le (by norm_num)).add a.cy.contDiffOn,z.div_eq_zero,z.curl_eq_zero⟩⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
