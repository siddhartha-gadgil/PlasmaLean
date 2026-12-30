/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditIdentify
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditGenerator
public import PlasmaLean.Design.CircularMovingGraphWallL2Nearby

/-! # Uniform wall estimates and identified traces in the linear group -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace


/-- The vessel and constants do not depend on the small perturbation,
the nearby fields, the heights or the three volume variations. -/
def WallL2.FixedNeighbourhood (i o : CurvedFace) (l : ℝ) (W : Set Space) (C : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space),
    WallL2.Move Ψ W ε → WallL2.NearbyFace i l Ψ ε X Y → WallL2.NearbyFace o l Ψ ε Y Z →
    WallL2.AtTests i o Ψ X Y Z W C ∧ WallL2.AtFlux i o Ψ X Y Z W C

namespace WallLinear
namespace Audit
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

/-- In this very group, the strong generator has the form domain
characterization below and both surface observables are the actual
Green normal traces of the displacement, coefficient by coefficient. -/
def PhysicalGroup :=
  ∀ γ ρ σ : ℝ, 0 < γ → 0 < ρ → 0 < σ →
    ∃ (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (r : Evolution u s),
    (∀ x z : s.V, ∀ y w : Dilation.KineticSpace v,
      HasDerivAt (fun t => r.flow.run t (x,y)) (z,-w) 0 ↔
        s.j z = y ∧ Represents s.j x w) ∧
    ∃ a : Labels u s, ∀ x : s.V,
      (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
        green (Core v) (coreField v ρ (s.j x)) (r.strain.d₁ x) φ =
        -heightWork (movedPoint Ψ i) (a.f x) φ) ∧
      (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
        green (Middle v) (shellField v σ (s.j x)) (r.strain.d₂ x) φ =
          heightWork (movedPoint Ψ i) (a.f x) φ - heightWork (movedPoint Ψ o) (a.g x) φ) ∧
      ∀ k : FaceMode, r.normal.h x k = WallLinear.coefficients i (a.f x) k ∧
        r.normal.g x k = WallLinear.coefficients o (a.g x) k

theorem physical_group (d : Dynamic u) (m : 0 < μ) : PhysicalGroup u := by
  intro γ ρ σ g hr hs
  obtain ⟨s,⟨r⟩⟩ := d γ ρ σ g hr hs
  exact ⟨s,r,fun _ _ _ _ => generator r.flow,identification u s r m g hr hs⟩

end Audit
end WallLinear

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
