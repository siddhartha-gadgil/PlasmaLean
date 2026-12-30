/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarPeriod
public import PlasmaLean.Design.CircularMovingGraphAuditNormalCoils

/-! # Normalized reference labels give the exact sign on both corrected sheets -/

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
open Contract

/-- Integrate the angular differential on the two faces to identify the
signs in the shell formula. This uses no star-shapedness of the sections. -/
theorem Aligned.one {i o : CurvedFace} {l μ p q ζ : ℝ} {U V Z : Set Space}
    (h : Aligned i o ζ) (r : ReferenceStack i o l μ p q U V Z)
    (inside : mirrorAxis ⊆ core i.R i.z) (u : ReferenceAudit.Normalized i.R i.z)
    (v : ReferenceAudit.Normalized o.R o.z) : ζ = 1 := by
  obtain ⟨σ,τ,ai,ao,rfl⟩ := h
  obtain ⟨A,c,z,val⟩ := Polar.shell_form r inside
  have w := Meridian.shell_equal r (FarAudit.axis_inside i r.oi) ai ao c z 0 0
  obtain ⟨mi,mo⟩ := Meridian.boundary r
  rw [Polar.period u r.pi c (fun x => val (mi (mem_range_self x))),
      Polar.period v r.po c (fun x => val (mo (mem_range_self x)))] at w
  have eq := mul_right_cancel₀ two_pi_pos.ne' w
  rw [← eq,← sq,← sq_abs,ai.1,one_pow]

theorem Coils.positive {i o : CurvedFace} {l μ p q η τ I ζ : ℝ}
    {K L T U V Z : Set Space} [CompactSpace ↥K]
    {h : CircleAudit.X K} {d : Data i o h}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {H : Space → Space}
    {W : Set (Parameter K)}
    (co : Coils d l μ p q η τ I ζ T L D H W)
    (r : ReferenceStack i o l μ p q U V Z)
    (inside : mirrorAxis ⊆ core i.R i.z) (u : ReferenceAudit.Normalized i.R i.z)
    (v : ReferenceAudit.Normalized o.R o.z) :
    Coils d l μ p q η τ I 1 T L D H W := by
  rw [← co.1.one r inside u v]
  exact co

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
