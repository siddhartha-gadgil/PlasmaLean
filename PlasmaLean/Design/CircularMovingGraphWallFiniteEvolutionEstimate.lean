/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHistory

/-! # Finite-amplitude estimates for a given smooth ideal solution -/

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

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

/-- A smooth ideal solution with prescribed initial positions. The
initial velocities are free up to the equations and the geometry. -/
structure Solution (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (I : Set ℝ) : Prop where
  motion : MotionOn v W m I
  launch : Launch m
  innerMass : 0 < ρ
  shellMass : 0 < σ
  adiabatic : 1 < γ
  equations : ∀ t ∈ I, Equations v H W μ p q ρ σ γ m t

def Estimate (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q C : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ : ℝ) :=
  ∀ {ρ σ γ : ℝ} {m : Paths} {I : Set ℝ}, Solution v H W μ p q ρ σ γ m I →
    IsCompact I → Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I →
    ∀ t ∈ I, ∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → radius f g ≤ δ →
    Graphs i o Ψ W f g (m.gap t) →
    Controls v i o W μ p q C f g (m.inner t) (m.shell t)
      (motionEnergy v μ ρ σ m 0 - motionEnergy v μ ρ σ m t)

include u in
/-- The loss of kinetic energy pays for the shape, the half-order
trace load and the density error. Only the current vacuum chart must
be small. There is no bound on accumulated material displacement. -/
theorem estimate (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), Estimate v H W μ p q C i o Ψ δ := by
  obtain ⟨δ,l,w⟩ := material_charts u pm pp pq (by norm_num : (0:ℝ) < 1/4)
  refine ⟨δ,l,?_⟩
  intro ρ σ γ m I sol ki k d hs t ht f g cf cg small graph
  obtain ⟨V,Φ,a,_,z,bd⟩ := w f g cf cg small
  obtain ⟨Y,y,e⟩ := payment u sol.motion k d sol.launch sol.adiabatic sol.equations hs ht
  rw [← e]
  exact bound u sol.motion ki k.isPreconnected hs ht sol.launch graph a z bd y
    pm pp pq sol.adiabatic

theorem Estimate.surface {δ : ℝ} (e : Estimate v H W μ p q C i o Ψ δ) (pm : 0 ≤ μ)
    (sol : Solution v H W μ p q ρ σ γ m I)
    (ki : IsCompact I) (k : Convex ℝ I) (d : UniqueDiffOn ℝ I)
    (hs : 0 ∈ I) (ht : t ∈ I) {f g : Label} (cf : FiniteLift.Regular f)
    (cg : FiniteLift.Regular g) (small : radius f g ≤ δ)
    (graph : Graphs i o Ψ W f g (m.gap t)) :
    (weightedRow i f f + weightedRow o g g)/2 ≤ motionEnergy v μ ρ σ m 0 :=
  (e sol ki k d hs t ht _ _ cf cg small graph).surface.trans
    (sub_le_self _ (motion_nonneg v m t pm sol.innerMass.le sol.shellMass.le))

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
