/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionEstimate

/-! # A first-exit bound derived from the equations and the initial velocity -/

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

/-- A first passage requires either large initial kinetic energy or
loss of the stated shape or chart bounds. There is no energy budget
hypothesis, and individual particles need not stay near their labels. -/
theorem Estimate.no_exit {δ : ℝ} (e : Estimate v H W μ p q C i o Ψ δ) (pm : 0 ≤ μ)
    {ε : ℝ} (pe : ε ∈ Ioc 0 δ) (R : ℝ) :
    ∃ a > (0:ℝ), ∀ {T ρ σ γ : ℝ} {m : Paths}, 0 < T →
      Solution v H W μ p q ρ σ γ m (Icc 0 T) →
      motionEnergy v μ ρ σ m 0 < a →
      ∀ f g : ℝ → Label, ContinuousOn (fun t => radius (f t) (g t)) (Icc 0 T) →
      radius (f 0) (g 0) < ε →
      (∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) = ε →
        SmoothLabel (f t) ∧ SmoothLabel (g t) ∧ FiniteLift.size 13 (f t) + FiniteLift.size 13 (g t) ≤ R ∧
        Graphs i o Ψ W (f t) (g t) (m.gap t)) →
      ∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) < ε := by

  obtain ⟨a,p,b⟩ := surface_barrier i o pe.1 R
  refine ⟨a,p,?_⟩
  intro T ρ σ γ m pt sol small f g c start data t ht
  by_contra! hit
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,w⟩ := intermediate_value_Icc ht.1 (c.mono sub)
    (show ε ∈ Icc (radius (f 0) (g 0)) (radius (f t) (g t)) from ⟨start.le,hit⟩)
  change radius (f x) (g x) = ε at w
  obtain ⟨cf,cg,l,graph⟩ := data x (sub hx) w
  have upper := e.surface pm sol isCompact_Icc (convex_Icc 0 T) (uniqueDiffOn_Icc pt)
    (left_mem_Icc.mpr pt.le) (sub hx) cf.toRegular cg.toRegular (w.le.trans pe.2) graph
  exact small.not_ge ((b cf cg l w.ge).trans upper)

include u in
theorem no_exit (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ,
    ∃ a > (0:ℝ), ∀ {T ρ σ γ : ℝ} {m : Paths}, 0 < T →
      Solution v H W μ p q ρ σ γ m (Icc 0 T) →
      motionEnergy v μ ρ σ m 0 < a →
      ∀ f g : ℝ → Label, ContinuousOn (fun t => radius (f t) (g t)) (Icc 0 T) →
      radius (f 0) (g 0) < ε →
      (∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) = ε →
        SmoothLabel (f t) ∧ SmoothLabel (g t) ∧ FiniteLift.size 13 (f t) + FiniteLift.size 13 (g t) ≤ R ∧
        Graphs i o Ψ W (f t) (g t) (m.gap t)) →
      ∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) < ε := by
  obtain ⟨δ,p,e⟩ := estimate u pm pp pq
  exact ⟨δ,p,fun _ pe R => e.no_exit pm pe R⟩

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
