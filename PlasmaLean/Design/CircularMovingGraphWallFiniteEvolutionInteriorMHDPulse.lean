/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDCauchy

/-! # Smooth perturbations at any interior point -/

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

variable {ε : ℝ}

theorem cost_global (h : tsupport V ⊆ Ω) (μ ρ : ℝ) :
    cost Ω μ ρ V = ∫ y, μ*ρ*‖V y‖^2 := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport (fun m => hy (h m))]

/-- The radii needed for the support, comparison and cutoff can all
be chosen inside any open side containing the marked point. -/
theorem data (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B) (h : x ∈ Ω) (q : 0 < ε) :
    ∃ (R : ℝ) (r : 0 < R) (V : Space → Space), closedBall x (5*R) ⊆ Ω ∧
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ ball x R ∧
      V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧ cost Ω μ ρ V < ε ∧
      Symmetric (matrix μ p ρ γ (cutoff x r)) (metric μ p ρ γ) ∧
      ContDiff ℝ ∞ (initial x r V B) ∧ HasCompactSupport (initial x r V B) := by
  obtain ⟨d,pd,i⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds h)
  let R := d/5
  have r : 0 < R := by unfold R; positivity
  have m : closedBall x (5*R) ⊆ Ω := by rwa [show 5*R = d by unfold R; ring]
  obtain ⟨V,c,k,l,b,e,u⟩ := small_pulse isOpen_ball (mem_ball_self r) μ ρ q
  have y : ball x R ⊆ Ω :=
    (ball_subset_ball (by linarith : R ≤ 5*R)).trans (ball_subset_closedBall.trans m)
  rw [cost_global l] at u
  refine ⟨R,r,V,m,c,k,l,b,e,?_,localized gas o s r m c⟩
  rwa [cost_global (l.trans y)]

/-- This is just the Cauchy input for the seven-component system.
It involves no plasma geometry, motion or constraint-preservation data. -/
def Solver : Prop := ∀ {A : Coeff Index} {ν : Index → State → ℝ} {f : Profile Index},
  Symmetric A ν → ContDiff ℝ ∞ f → HasCompactSupport f → Solvable A f

/-- Any smooth velocity compactly supported in the designated inner
ball is allowed, irrespective of its amplitude. -/
theorem compact_launch (solve : Solver) (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall x (5*R) ⊆ Ω) (c : ContDiff ℝ ∞ V)
    (l : tsupport V ⊆ ball x R) :
    ∃ τ > (0:ℝ), ∃ P, Cell Ω B P μ p ρ γ (Icc 0 τ) ∧ Material.velocity P 0 = V := by
  obtain ⟨a,b,d⟩ := localized gas o s r m c
  exact realization gas o s r m l (solve a b d)

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
