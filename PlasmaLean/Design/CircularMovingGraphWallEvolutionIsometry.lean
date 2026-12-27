/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionUnitary
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionFamily

/-! # The unshifted energy on the physical wall phase space -/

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
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- The energy completion discards only zero-energy directions. On the
original physical phase space its map and the group law agree exactly
with the weak displacement solution. -/
theorem Evolution.isometry (a : Evolution u s) :
    ∃ e : ShiftCompletion (0 : s.V × Dilation.KineticSpace v →ₗ[ℝ] Dilation.KineticSpace v)
        (phaseEnergy s.j) 0,
    (∀ z, ‖e.i z‖^2 = energy u s z) ∧
    ∃ U : ℝ → e.V ≃ₗᵢ[ℝ] e.V,
      (∀ t z, U t (e.i z) = e.i (a.flow.run t z)) ∧
      (∀ x, U 0 x = x) ∧ (∀ r t x, U (r+t) x = U r (U t x)) ∧
      ∀ x, Continuous (fun t => U t x) :=
  ⟨unshifted s.j s.bound,unshifted_norm s.j _,unitary_action s.j _ a.flow⟩

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
