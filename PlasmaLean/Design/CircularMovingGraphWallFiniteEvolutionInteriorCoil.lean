/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorExistence
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall

/-! # Compressive ideal motion on corrected families of conducting walls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

open WallPath.Nonlinear.Evolution WallPath.Nonlinear.Evolution.Interior

variable {K W : Set Space} {l μ p q b : ℝ} {j : Jet K 0} {A M G F : Map3}
    {H : Space → Space} {v : TraceVacuum l j A M G F}

/-- Any particle in the open core can be set in motion at arbitrarily
small cost, while the same two pressure interfaces remain at rest. -/
def InteriorPulses (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) :=
  ∀ x ∈ core v.R v.z, ∀ ρ γ ε : ℝ, 0 < ρ → 1 < γ → 0 < ε →
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧ MovingPulse v H W μ p q ρ γ x ε V

theorem WallData.pulses {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U J D : Set Space}
    {C : ℝ} (u : WallData v H μ p q b i o U J D W Ψ C) (pm : 0 < μ) (pp : 0 < p) :
    InteriorPulses v H W μ p q :=
  fun _ hx _ _ _ pr pg e => exists_motion u ⟨pm,pp,pr,pg⟩ hx e

def PulsedWall (μ p q b : ℝ) : CoilRequirement := fun v H =>
  ∃ i o U J D W Ψ C, WallData v H μ p q b i o U J D W Ψ C ∧ InteriorPulses v H W μ p q

theorem coil_wall_motion (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ p q τ (PulsedWall μ p q b) := by
  refine (coil_wall μ p q τ b hp pq qh pt pb).mono (fun _ _ h => ?_)
  obtain ⟨i,o,U,J,D,W,Ψ,C,u⟩ := h
  exact ⟨i,o,U,J,D,W,Ψ,C,u,u.pulses hp (qh.trans pq)⟩

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
