/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLift

/-! # Selecting both physical azimuth charts through the coil limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift Fields.CylAlgebra TraceProduct
open scoped RealInnerProductSpace ContDiff

open Metric

variable {i o : CurvedFace} {μ p q τ l : ℝ} {U V D : Set Space}

/-- The covers and clearances are uniform in the requested field amplitude.
For each minimum amplitude there is a finite-mount family, with all the
usual fixed-wall requirements selectable at the same time. -/
theorem polar_coils {C : CurvedFace → CurvedFace → ℝ → Prop} {req : CoilRequirement}
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pt : 0 < τ)
    (hc : ByNarrowing C) (hd : ByTracing μ p q C req) :
    ∃ (K : ℝ≥0) (ρ : ℝ), 0 < ρ ∧ ∀ M : ℝ, WeakCoilFamily μ p q τ
      (fun {_} {l} {_} {_ _ _ _} v H => req v H ∧ PolarShape K ρ v H ∧ M < l) := by
  obtain ⟨K,ρ,pρ,supply⟩ := reference_cover hc μ p q τ 1 hp pq qh pt one_pos
  refine ⟨K,ρ,pρ,?_⟩
  intro M
  obtain ⟨l,pl,large,i,o,U,V,D,r,ctrl,c,extra,cov⟩ := supply M
  exact weak_from_stack hp pq qh pl r ctrl extra ⟨c,cov,large⟩ (trace_polar hd K pρ M)

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
