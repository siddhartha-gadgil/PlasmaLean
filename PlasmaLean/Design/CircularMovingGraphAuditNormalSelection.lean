/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarCoils
public import PlasmaLean.Design.CircularMovingGraphAuditNormalUnique

/-! # Choose the physical representatives before the compact set and tolerance -/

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
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

open ReferenceAudit

variable {i o : CurvedFace} {l μ p q τ I₀ κ η₀ : ℝ} {P : Poly} {R z : ℝ → ℝ → ℝ}
    {Ω V O N K : Set Space} {I : Space → Space} {a : HarmonicSide (core o.R o.z)ᶜ}

/-- On a single open parameter neighbourhood the four trace maps and
pressure are C¹. A single choice of the three physical regions and both
plasma fields works for all compact subsets and all accuracies. -/
theorem Correction.traces [CompactSpace ↥K]
    (c : Correction i o l μ p q τ I₀ I a K) (r : ReferenceStack i o l μ p q Ω V O)
    {V₀ : Set Space} (op : IsOpen V₀)
    (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space)
      (h : X K) (v : Data i o h) (U : Set (Parameter K))
      (Φ : Parameter K → Space ≃ₜ Space) (P Q : Parameter K → Space → Space),
      L ⊆ V₀ ∧ circle 0 ∉ L ∧ Deformation i o K L D ∧
      (∀ y : K, h.val y = l • I y) ∧ v.Result l μ p q ∧
      IsOpen U ∧ (0,h) ∈ U ∧
      ContDiffOn ℝ 1 (l • v.A) U ∧ ContDiffOn ℝ 1 (l • v.B) U ∧
      ContDiffOn ℝ 1 (l • v.C) U ∧ ContDiffOn ℝ 1 (l • v.E) U ∧
      ContDiffOn ℝ 1 (v.pressure l μ p q) U ∧
      (∀ w ∈ U, v.Solution D l w (Φ w) (P w) (Q w)) ∧
      ∀ T : Set Space, IsCompact T → T ⊆ core i.R i.z \ V₀ →
        ∀ η > (0:ℝ),
        (∀ᶠ w in 𝓝 (0,h), T ⊆ Φ w '' core i.R i.z ∧
          ∀ y ∈ T, ‖P w y - (l • i.X) y‖ < η ∧
            ‖fderiv ℝ (P w) y - fderiv ℝ (l • i.X) y‖ < η) ∧
        ∀ W ∈ 𝓝 (0,h), PeriodAudit.Coils v l μ p q η τ I₀ 1 T L D (I + a.Y) W := by
  classical
  obtain ⟨D,L,h,v,sub,away,mov,_,vals,res,_,done⟩ := c.2.2 V₀ op ai ao
  have small := (done ∅ isCompact_empty (empty_subset _) 1 one_pos).1
  obtain ⟨U,full,ou,inU⟩ := _root_.mem_nhds_iff.mp small
  have reg := fun w (hw : w ∈ U) => (full hw).1
  have go : ∀ w ∈ U, ∃ Φ P Q, v.Solution D l w Φ P Q := by
    intro w hw
    obtain ⟨Φ,P,Q,s,_⟩ := (full hw).2
    exact ⟨Φ,P,Q,s⟩
  let _ : Nonempty (Space ≃ₜ Space) := ⟨Homeomorph.refl _⟩
  choose! Φ P Q sol using go
  refine ⟨D,L,h,v,U,Φ,P,Q,sub,away,mov,vals,res,ou,inU,
    fun w hw => (reg w hw).1.contDiffWithinAt,
    fun w hw => (reg w hw).2.1.contDiffWithinAt,
    fun w hw => (reg w hw).2.2.1.contDiffWithinAt,
    fun w hw => (reg w hw).2.2.2.1.contDiffWithinAt,
    fun w hw => (reg w hw).2.2.2.2.contDiffWithinAt,sol,?_⟩
  intro T tc ts η pe
  obtain ⟨close,coils⟩ := done T tc ts η pe
  refine ⟨?_,coils⟩
  filter_upwards [close,ou.mem_nhds inU] with w good iw
  obtain ⟨Ψ,A,B,s,inside,est⟩ := good.2
  exact s.transfer (sol w iw) r inside est

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
