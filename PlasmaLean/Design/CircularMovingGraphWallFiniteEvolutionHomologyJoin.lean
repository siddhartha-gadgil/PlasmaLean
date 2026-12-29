/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyMomentum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyUniform
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyVolume

/-! # The full moving equations from a local shell solution -/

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

namespace Homology

open Drift Hyperbolic Interior

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {T : ℝ}

include u

theorem from_flow (pr : 0 < ρ) (ps : 0 < σ)
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (z : 0 ∈ I)
    (a : P 0 = Homeomorph.refl _)
    (r : ∀ t ∈ I, Slice φ k P t ∧
      Interior.Balance (Drift.testing φ) v.G P μ q σ (4/3) t) :
    Solution v H W μ p q ρ σ (4/3) (paths P) I := by
  have l := (r 0 z).1.regular
  have e : core v.S v.w ⊆ W := subset_closure.trans u.gap
  refine ⟨⟨l,l,l,fun _ ht _ _ => (r _ ht).1.positive _,
    fun _ ht _ _ => (r _ ht).1.positive _,fun _ ht => (r _ ht).1.chart d e,
    fun _ _ => rfl, fun _ _ => rfl⟩,⟨a,a,a⟩,pr,ps,by norm_num,?_⟩
  intro t ht
  obtain ⟨h,b⟩ := r t ht
  exact ⟨_,h.static d (outer_side u).md (Rest.vacuum u),Homology.momentum u ρ σ d h b⟩

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
