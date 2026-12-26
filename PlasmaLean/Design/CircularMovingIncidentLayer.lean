/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumMoment
public import PlasmaLean.Design.CircularMovingMomentFrames

/-! # An incident dipole layer from three coordinate frames -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

open SmoothBoundary

open CoilControl

theorem incident_layer (o : CurvedFace) (out : o.Outward (core o.R o.z))
    (cp : IsCompact (closure (core o.R o.z)))
    {Ω : Set Space} {H : Space → Space}
    (pos : ∀ a u, 0 < o.R a u)
    (thin : ∀ x ∈ closure (core o.R o.z), Metric.infDist x mirrorAxis < 1)
    (sub : closure (core o.R o.z) ⊆ Ω) (vac : VacuumField Ω H)
    {K : Set Space} (inc : K ⊆ core o.R o.z) {μ : ℝ} (pm : 0 < μ) :
    let I := toroidalPeriod H o.R o.z 0 / axisPeriod (linkField μ 1)
    ∃ (F : Fin 3 × ↥angularCell → Frame K) (c : Fin 3 × ↥angularCell → ℝ),
      Continuous (fun q => (F q).centre) ∧ Continuous (fun q => (F q).u) ∧
      Continuous (fun q => (F q).v) ∧ Continuous c ∧
      EqOn H (fun y => I • filamentField μ 1 CoilControl.link 0 (2*π) y +
        ∫ q, c q • dipole μ (F q).centre (F q).u (F q).v y ∂Measure.count.prod squareMeasure)
        (core o.R o.z) := by
  obtain ⟨w,cw,e⟩ := o.vacuum_moment out cp pos thin sub vac pm
  obtain ⟨f,c,cc,cu,cv,ca,r⟩ := moment_frames o inc cw pm
  refine ⟨f,c,cc,cu,cv,ca,?_⟩
  intro y hy
  exact (e hy).trans (congrArg (_ + ·) (r hy))

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
