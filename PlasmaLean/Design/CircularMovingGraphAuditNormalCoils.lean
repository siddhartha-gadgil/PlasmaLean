/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalRegular
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodNormal

/-! # Corrected fields, the pressure linearization and the finite coils in one chart -/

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

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

variable {N O : Set Space} {I : Space → Space} {a : HarmonicSide (core o.R o.z)ᶜ}

theorem traces_and_coils (r : ReferenceStack i o l μ p q U V O) (hp : 0 < μ) (pl : 0 < l)
    {τ I₀ : ℝ} (limit : |I₀| ∈ Ioo 0 τ)
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I₀)
    (e : IncidentAudit.Germ o O N I a) (inside : closure (core o.R o.z) ⊆ interior K)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ core o.R o.z ∪ N) (inc : K ⊆ core s.R s.z)
    {V₀ : Set Space} (op : IsOpen V₀)
    (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space)
      (h : X K) (v : Data i o h),
      L ⊆ V₀ ∧ circle 0 ∉ L ∧ Deformation i o K L D ∧
      (∃ C > (0:ℝ), ∀ k ≤ 15, ∀ x y, ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C * ‖x‖) ∧
      (∀ y : K, h.val y = l • I y) ∧ v.Result l μ p q ∧
      (∀ᶠ w in 𝓝 (0,h), v.models l D L i.X i.Y (I + a.Y) w) ∧
      ∀ T : Set Space, IsCompact T → T ⊆ core i.R i.z \ V₀ →
        ∀ η > (0:ℝ),
        (∀ᶠ w in 𝓝 (0,h), (ContDiffAt ℝ 1 (l • v.A) w ∧ ContDiffAt ℝ 1 (l • v.B) w ∧
            ContDiffAt ℝ 1 (l • v.C) w ∧ ContDiffAt ℝ 1 (l • v.E) w ∧
            ContDiffAt ℝ 1 (v.pressure l μ p q) w) ∧
          ∃ Φ P Q, v.Solution D l w Φ P Q ∧ T ⊆ Φ '' core i.R i.z ∧
            ∀ y ∈ T, ‖P y - (l • i.X) y‖ < η ∧
              ‖fderiv ℝ P y - fderiv ℝ (l • i.X) y‖ < η) ∧
        ∀ W ∈ 𝓝 (0,h),
        ∃ ζ : ℝ, |ζ| = 1 ∧ PeriodAudit.Coils v l μ p q η τ I₀ ζ T L D (I + a.Y) W := by
  have b := germ_base r pl e inside (inc.trans (subset_closure.trans sc))
  let A := V₀ \ ({circle 0} : Set Space)
  have si : range i.toTestFace.map ⊆ A := by
    intro x m
    refine ⟨ai m,?_⟩
    rintro (rfl : x = circle 0)
    exact pathComponentIn_subset b.axis m
  have so : range o.toTestFace.map ⊆ A := by
    intro x m
    refine ⟨ao m,?_⟩
    rintro (rfl : x = circle 0)
    exact pathComponentIn_subset (r.dom.nested b.axis) m
  obtain ⟨D,L,h,d,sl,lift,lin,hI,res,model,coils⟩ :=
    PeriodAudit.normal_coils r hp pl limit cal e inside s out cp radius thin sc inc
      (op.sdiff isClosed_singleton) si so
  have away : circle 0 ∉ L := fun m => (sl m).2 rfl
  have sub : L ⊆ V₀ := sl.trans sdiff_subset
  refine ⟨D,L,h,d,sub,away,lift,lin,hI,res,model,?_⟩
  intro T ct st η pe
  exact ⟨d.traces r pl b lift away model ct
    (fun _ h => ⟨(st h).1,fun m => (st h).2 (sub m)⟩) pe,
    coils T ct (fun _ h => ⟨(st h).1,fun m => (st h).2 m.1⟩) η pe⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
