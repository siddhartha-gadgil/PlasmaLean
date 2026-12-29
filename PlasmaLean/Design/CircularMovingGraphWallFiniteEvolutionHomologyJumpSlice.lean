/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpGamma
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJoin

/-! # Exact exponent threshold for the expanding inner-sheet construction -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}


theorem Slice.collar {D E : Set Space} (h : Slice φ k P t) (d : Drift.Cut φ D E) :
    Jump.Collar D E {x | 25/32 < φ x} (a k t) 0 (Drift.paths P) t := by
  refine ⟨h.scale,isOpen_lt continuous_const d.smooth.continuous,?_,?_,?_,?_⟩
  · intro x hx
    change _ < φ x
    rw [d.core (frontier_subset_closure hx)]
    norm_num
  · intro x hx
    exact d.shell (subset_tsupport _ (show φ x ≠ 0 from
      ne_of_gt ((by norm_num : (0:ℝ) < 25/32).trans hx)))
  · intro x hx
    exact (h.high x hx.1).1.trans (add_zero _).symm
  intro x hx
  exact (h.high x hx.1).1.trans (add_zero _).symm

include u

theorem forced_exponent (pm : μ ≠ 0) (pq : p ≠ q)
    (d : Drift.Cut φ (core v.R v.z) (core v.S v.w))
    (w : Solution v H W μ p q ρ σ γ (Drift.paths P) I) (ht : t ∈ I)
    (h : Slice φ k P t) (n : k ≠ 0) (b : t ≠ 0) :
    γ = (4:ℝ)/3 := by
  apply Jump.gamma u pm pq w ht (h.collar d)
  rw [a,ne_eq,add_eq_left]
  exact mul_ne_zero n b

/-- For this family the restriction is necessary and sufficient. The shell
balance hypothesis concerns only the open transition layer. -/
theorem solve_iff (pm : μ ≠ 0) (pq : p ≠ q) (pr : 0 < ρ) (ps : 0 < σ)
    (d : Drift.Cut φ (core v.R v.z) (core v.S v.w)) (z : 0 ∈ I)
    (s : P 0 = Homeomorph.refl _) (ht : t ∈ I) (n : k ≠ 0) (b : t ≠ 0)
    (h : ∀ t ∈ I, Slice φ k P t ∧
      Interior.Balance (Drift.testing φ) v.G P μ q σ γ t) :
    Solution v H W μ p q ρ σ γ (Drift.paths P) I ↔ γ = (4:ℝ)/3 := by
  refine ⟨fun w => forced_exponent u pm pq d w ht (h _ ht).1 n b,?_⟩
  intro e
  subst γ
  exact from_flow u pr ps d z s h

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
