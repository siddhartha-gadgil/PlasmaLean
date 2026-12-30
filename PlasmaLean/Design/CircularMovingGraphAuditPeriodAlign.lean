/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodFinish
public import PlasmaLean.Design.CircularMovingGraphAuditGauss
public import PlasmaLean.Design.CircularMovingFluxOrientation
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceData

/-! # Choosing the same physical meridian on the two reference faces -/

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

variable {U V Z : Set Space}

/-- Relative orientation of the two poloidal labels. This is retained
when the fields and the interfaces are corrected. -/
def Aligned (i o : CurvedFace) (ζ : ℝ) : Prop :=
  ∃ σ τ : ℝ, Meridian.Orientation i σ ∧ Meridian.Orientation o τ ∧ ζ = σ * τ

theorem oriented_align (r : ReferenceStack i o l μ p q U V Z) {I : ℝ}
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I) :
    ∃ ζ : ℝ, |ζ| = 1 ∧ Aligned i o ζ ∧ ∀ φ, ζ * Stress.meridional o.toTestFace.map (l • i.Y) φ = μ*I := by
  obtain ⟨σ,ai⟩ := i.flux_orientation
  obtain ⟨τ,ao⟩ := o.flux_orientation
  have vi : Meridian.Orientation i σ := ai
  have vo : Meridian.Orientation o τ := ao
  have cp := (r.dom.co.diff r.dom.oi).isClosed
  have vac := r.vg.smul l
  obtain ⟨A,c,e⟩ := ExteriorDecay.extend cp vac.isOpen r.dom.middle
    (vac.contDiffOn.of_le (by norm_num))
  have h : ∀ x ∈ closure (core o.R o.z) \ core i.R i.z, fieldCurl A x = 0 := by
    intro x m
    rw [fieldCurl,(e x m).fderiv_eq]
    exact vac.curl_eq_zero _ (r.dom.middle m)
  have change (u : CurvedFace)
      (s : range u.toTestFace.map ⊆ closure (core o.R o.z) \ core i.R i.z) (φ : ℝ) :
      Stress.meridional u.toTestFace.map A φ = Stress.meridional u.toTestFace.map (l • i.Y) φ := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(e _ (s (mem_range_self (t,φ)))).eq_of_nhds]
  have sq : σ * σ = 1 := by rw [← sq,← sq_abs,vi.1,one_pow]
  refine ⟨σ*τ,by rw [abs_mul,vi.1,vo.1,one_mul],⟨σ,τ,vi,vo,rfl⟩,fun φ => ?_⟩
  have g := Meridian.shell_equal r (FarAudit.axis_inside i r.oi) vi vo c h φ φ
  obtain ⟨mi,mo⟩ := Meridian.boundary r
  rw [change i mi,change o mo,cal] at g
  rw [mul_assoc,← g,← mul_assoc,sq,one_mul]

theorem align (r : ReferenceStack i o l μ p q U V Z) {I : ℝ}
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I) :
    ∃ ζ : ℝ, |ζ| = 1 ∧ ∀ φ, ζ * Stress.meridional o.toTestFace.map (l • i.Y) φ = μ*I := by
  obtain ⟨ζ,h,_,per⟩ := oriented_align r cal
  exact ⟨ζ,h,per⟩

theorem zero_inner (r : ReferenceStack i o l μ p q U V Z) :
    Stress.ZeroPeriod i.toTestFace.map (l • i.X) :=
  core_meridian i r.oi (FarAudit.axis_inside i r.oi) r.dom.ci r.pi
    (fun y m => tube_domain (r.thin y (subset_closure (r.nest m))) (le_refl (infDist y mirrorAxis)))
    (r.vi.smul l) r.dom.first
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
