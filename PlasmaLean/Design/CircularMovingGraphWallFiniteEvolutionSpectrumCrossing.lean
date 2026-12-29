/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumFinite

/-! # A necessary high-frequency alternative at first passage -/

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

namespace Spectrum

variable {f g : Label} {ε δ : ℝ} {S : Finset FaceMode}

/-- Without a stronger regularity bound the part of the radius on
any finite set is small for small initial kinetic energy. -/
def LowModes (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ B : ℝ) :=
  ∀ {ρ σ γ : ℝ} {m : Paths} {I : Set ℝ}, Solution v H W μ p q ρ σ γ m I →
    IsCompact I → Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I →
    ∀ t ∈ I, ∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → radius f g ≤ δ →
    Graphs i o Ψ W f g (m.gap t) → ∀ S,
      (inside S f + inside S g)^2 ≤ B * price S * motionEnergy v μ ρ σ m 0

include u in
theorem low_modes (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∃ B ≥ (0:ℝ), LowModes v H W μ p q i o Ψ δ B := by
  obtain ⟨δ,k,e⟩ := estimate u pm pp pq
  obtain ⟨B,l,b⟩ := finite_bound i o
  refine ⟨δ,k,B,l,?_⟩
  intro ρ σ γ m I h ki c d z t ht f g cf cg a graph S
  exact (b cf.continuous cg.continuous S).trans
    (mul_le_mul_of_nonneg_left (e.surface pm h ki c d z ht cf cg a graph)
      (mul_nonneg l (nonneg S)))

variable {B : ℝ}

/-- With a small kinetic launch a crossing must occur almost entirely
outside any preassigned finite set of modes. -/
theorem LowModes.crossing (e : LowModes v H W μ p q i o Ψ δ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) (S : Finset FaceMode) {r : ℝ} (pr : 0 < r)
    (sol : Solution v H W μ p q ρ σ γ m I) (ki : IsCompact I) (c : Convex ℝ I)
    (d : UniqueDiffOn ℝ I) (z : 0 ∈ I) (ht : t ∈ I)
    (small : B * price S * motionEnergy v μ ρ σ m 0 < r^2)
    (cf : FiniteLift.Regular f) (cg : FiniteLift.Regular g)
    (hit : radius f g = ε) (w : Graphs i o Ψ W f g (m.gap t)) :
    ε-r < outside S f + outside S g := by
  have a := (e sol ki c d z t ht f g cf cg (hit.le.trans pe.2) w S).trans_lt small
  have l : inside S f + inside S g < r := by
    by_contra! h
    exact a.not_ge (pow_le_pow_left₀ pr.le h 2)
  unfold radius at hit
  linarith only [l,split cf S,split cg S,hit]

end Spectrum

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
