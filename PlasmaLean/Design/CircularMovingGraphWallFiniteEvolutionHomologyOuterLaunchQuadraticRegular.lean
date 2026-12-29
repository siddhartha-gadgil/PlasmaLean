/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticComponent
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticRates

/-! # Spatial C³ regularity of the first and second vacuum pressure rates -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}


include u

theorem VacuumLaw.rate_regular (h : VacuumLaw u R P) (a : SmoothClock W R) :
    FaceRegular o 3 (firstRate P) ∧ FaceRegular o 3 (secondRate P) := by
  have r (z : Plane) : ContDiffAt ℝ 3 (firstRate P) z ∧
      ContDiffAt ℝ 3 (secondRate P) z := by
    let w := movedNormal Ψ o z
    have d : componentWeight Ψ o R w 0 z ≠ 0 := by
      rw [componentWeight,first_J a.initial,first_F a.initial]
      simp [w,u.reg.normal_unit,(u.reg.area_pos o z).ne']
    exact extract_rates (weight_smooth u a w) d (h.path u) h.regular.self_of_nhds.2.1.1
      (component_regular u h a w)
  have e (y z : Plane) (j : o.toTestFace.map y = o.toTestFace.map z) :
      (fun t => P t y) =ᶠ[𝓝 (0:ℝ)] (fun t => P t z) := by
    filter_upwards [h.regular] with t f using f.2.1.2 _ _ j
  refine ⟨⟨contDiff_iff_contDiffAt.mpr (fun y => (r y).1),?_⟩,
    ⟨contDiff_iff_contDiffAt.mpr (fun y => (r y).2),?_⟩⟩
  · intro y z j
    exact (e y z j).deriv_eq
  intro y z j
  exact Filter.EventuallyEq.deriv_eq ((e y z j).eventuallyEq_nhds.mono fun _ b => b.deriv_eq)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
