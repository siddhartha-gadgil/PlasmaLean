/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditPersistence
public import PlasmaLean.Design.CircularMovingGraphReferenceExistence

/-! # Unit circle witnesses for a selectable winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

/-- A single admissible additional request on the compact set and tolerance
in the coil supply. The reference field in that supply may be presented by
a different polynomial. Its *value* must coincide with the fixed core field.
Any extra winding or pressure constraints are untouched. -/
theorem prepare {i o : CurvedFace} {l μ τ : ℝ} {P : Poly}
    (extra : ReferenceInterior i o l μ τ) (hx : i.X = target P) (pl : 0 < l) :
    ∃ (Q : Poly), IsHarmonic Q ∧ Seed.Fits Q ∧
    ∃ (s t : InteriorSeed Q) (S : Set Space) (ε : ℝ),
      IsCompact S ∧ S ⊆ core i.R i.z ∧ 0 < ε ∧
      ∀ {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : AnglePoint → Space}
        (v : TraceVacuum l j A B D E) (H : Space → Space),
        VacuumField (core v.R v.z) v.F → S ⊆ core v.R v.z →
        (∀ y ∈ S, ‖v.F y - (l • target P) y‖ < ε ∧
          ‖fderiv ℝ v.F y - fderiv ℝ (l • target P) y‖ < ε) →
        Pair s t (v.field H) (core v.R v.z) := by
  obtain ⟨Q,eq,hh,fit,sm,_,pa,sub⟩ := extra.2.1
  obtain ⟨s,t,S,ε,cp,inside,_,_,_,_,pe,go⟩ := persistent sm hh fit pa pl sub
  refine ⟨Q,hh,fit,s,t,S,ε,cp,inside,pe,?_⟩
  intro K n j A B D E v H vac inc close
  apply go (v.vacuum_field_core H vac) inc
  intro y hy
  rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ (inc hy),← eq,hx]
  exact (close y hy).1

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
