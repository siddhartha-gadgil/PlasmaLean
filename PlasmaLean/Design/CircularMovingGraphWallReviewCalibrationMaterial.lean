/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationRings

/-! # Arbitrary independent material diffeomorphisms in the exact comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


include u

/-- Material motions preserving the open plasma cells give the prescribed
density and Piola law, and hence the exact calibration. They can slip past
each other. Only the subsequent common chart is required to be small. -/
theorem Fields.material (a : Fields v H W) :
    ∃ η₀ ∈ Ioo (0:ℝ) 1, ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → tsupport V ⊆ W → Size V h → h ≤ η₀ →
      ∀ γ > (1:ℝ), ∀ {T S : Space ≃ₜ Space} {Z : Space → Space},
      Motion (core v.R v.z) T → Motion (ring₁ v) S →
      NullFlux (core v.R v.z) (pushField T v.F - v.F) →
      NullFlux (ring₁ v) (pushField S v.G - v.G) →
      NullFlux (ring₂ v W) Z →
      Mass (core v.R v.z) γ (density T) ∧ Mass (ring₁ v) γ (density S) ∧
      MaterialLaw (core v.R v.z) v.F T Φ ∧ MaterialLaw (ring₁ v) v.G S Φ ∧
      ∃ t : Trial v W γ, t.X = pushField T v.F - v.F ∧ t.Y = pushField S v.G - v.G ∧
        t.Z = Z ∧ t.n = density T ∧ t.m = density S ∧
        t.changeEnergy H V μ p q =
          a.discrepancy Φ t + t.internal V μ p q - a.changeOfRegion Φ μ p q := by
  obtain ⟨r,pr,k⟩ := a.calibration u
  refine ⟨r,pr,?_⟩
  intro V Φ h w sv z l γ pg T S Z t s x y q
  have u₁ := t.mass v.dom.ci v.dom.oi.measurableSet γ
  have u₂ := s.mass (v.dom.co.of_isClosed_subset isClosed_closure
    (closure_mono sdiff_subset))
    (v.dom.oo.measurableSet.diff isClosed_closure.measurableSet) γ
  exact ⟨u₁,u₂,t.law w _,s.law w _,admissible u x y q u₁ u₂,
    rfl,rfl,rfl,rfl,rfl,k w sv z l γ pg _⟩

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
