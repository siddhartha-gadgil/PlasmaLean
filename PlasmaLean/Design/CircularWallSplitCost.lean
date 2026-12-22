/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCompatibleShellEndpoints
public import PlasmaLean.Design.CircularWallCurvedEnergy

/-! # Separate magnetic and compressive costs in the path limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def magneticCost (Φ : ℝ → Space ≃ₜ Space) (Y : Space → Space) (D : Set Space) :=
  ∫ x in D, ‖deriv (fun t => fieldPath Φ Y t x) 0‖^2

def compressionCost (Φ : ℝ → Space ≃ₜ Space) (D : Set Space) (γ p μ : ℝ) :=
  μ*γ*p*(∫ x in D, (deriv (fun t => jacPath Φ t x) 0)^2)

def normalizeCost (L x : ℝ) := ((2*π)⁻¹)^2 * x / L^2

theorem split_cost (Ψ Χ : ℝ → Space ≃ₜ Space) (F G : Space → Space) (D T : Set Space)
    (γ p q μ L v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (pm : 0 < μ) (pg : 1 < γ) :
    let E := normalizeCost L (magneticCost Ψ F D + magneticCost Χ G T + v^2)
    let P := normalizeCost L (compressionCost Ψ D γ p μ + compressionCost Χ T γ q μ)
    0 ≤ E ∧ 0 ≤ P ∧
      ((2*π)⁻¹)^2 * (plasmaCost Ψ F D γ p μ + plasmaCost Χ G T γ q μ + v^2) / L^2 = E + P := by
  have pos : 0 < γ := by linarith
  dsimp only [normalizeCost,magneticCost,compressionCost,plasmaCost]
  refine ⟨?_,?_,by ring⟩ <;> positivity

def CurvedFace.normalSpeed (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (q : Plane) : ℂ :=
  (inner ℝ (deriv (fun s => Φ s (i.toTestFace.map q)) 0) (-i.N q) : ℝ)

end Persist

end PlasmaLean.Circular.Construction.Flow
