/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyBranch

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyTheorem

/-! # Uniform local existence with continuous dependence in the launch class -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

variable {Z : Velocities a R L → ℝ → Profile Index}
    {P : Velocities a R L → ℝ → Space ≃ₜ Space}

/-- A common choice of Eulerian Cauchy solutions with continuous
spatial derivatives through order four. The material realization can
be chosen afterwards without changing those Eulerian variables. -/
theorem continuous_branch (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (L : ℝ) :
    ∃ T C τ Z P, Branch Ω B μ p ρ γ a r L T C τ Z P ∧ ContinuousJets Z T := by
  have j := matrix_symm gas (cutoff a r).contDiff (cutoff a r).hasCompactSupport
  obtain ⟨T,pt,C,pc,Y,b,h⟩ := j.wellposed (ceiling μ ρ a r B L)
  let F := lift gas o s r m (L := L)
  let Z := Y ∘ F
  obtain ⟨τ,P,z⟩ := branch gas o s r m pt pc (Z := Z)
    (fun v => (b (F v)).1) (fun v => (b (F v)).2)
  refine ⟨T,C,τ,Z,P,z,?_⟩
  intro v t ht x i w hw
  have c : Continuous F := lift_continuous gas o s r m
  exact (h (F v) t ht x i w hw).comp (x:=(v,t,x))
    ((c.comp continuous_fst).prodMk continuous_snd).continuousAt

theorem Branch.zero (h : Branch Ω B μ p ρ γ a r L T C τ Z P)
    (l : 0 ≤ L) (ht : t ∈ Icc 0 τ) (x : Space) :
    physical B (P (origin a R l)) t x = quiet B t x := by
  by_cases m : x ∈ closedBall a (2*R)
  · have j : x ∈ ball a (3*R) := closedBall_subset_ball (by linarith) m
    exact (h.inside _ t ht j).trans (h.background _ rfl t ht j)
  exact h.fixed _ t ht m

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
