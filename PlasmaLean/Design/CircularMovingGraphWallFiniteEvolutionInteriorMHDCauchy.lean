/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDAnalytic

/-! # One compact Cauchy problem suffices for a plasma-side motion -/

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

def cutoff (a : Space) (r : 0 < R) : ContDiffBump a :=
  ⟨4*R,5*R,by positivity,by linarith⟩

def initial (a : Space) (r : 0 < R) (V B : Space → Space) : Profile Index :=
  (cutoff a r : Space → ℝ) • launch V B

theorem initial_eq (a : Space) (r : 0 < R) (V B : Space → Space) :
    EqOn (initial a r V B) (launch V B) (closedBall a (4*R)) := by
  intro x hx
  change cutoff a r x • launch V B x = _
  rw [(cutoff a r).one_of_mem_closedBall hx,one_smul]

theorem initial_compact (a : Space) (r : 0 < R) (V B : Space → Space) :
    HasCompactSupport (initial a r V B) := (cutoff a r).hasCompactSupport.smul_right

theorem initial_smooth (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (c : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (initial a r V B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ tsupport (cutoff a r : Space → ℝ)
  · rw [(cutoff a r).tsupport_eq] at h
    exact (cutoff a r).contDiff.contDiffAt.smul
      (launch_regular c.contDiffAt (side_analytic o s (m h)).contDiffAt)
  apply (contDiffAt_const (c := (0 : State))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  change cutoff a r y • launch V B y = 0
  rw [show cutoff a r y = 0 from hy,zero_smul]

/-- The launch and the coefficients are cut off simultaneously. No
constraint on div B is required on the auxiliary support annulus. -/
theorem localized (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (c : ContDiff ℝ ∞ V) :
    Symmetric (matrix μ p ρ γ (cutoff a r)) (metric μ p ρ γ) ∧
      ContDiff ℝ ∞ (initial a r V B) ∧ HasCompactSupport (initial a r V B) :=
  ⟨matrix_symm gas (cutoff a r).contDiff (cutoff a r).hasCompactSupport,
    initial_smooth o s r m c,initial_compact a r V B⟩

theorem realization (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (l : tsupport V ⊆ ball a R)
    (q : Solvable (matrix μ p ρ γ (cutoff a r)) (initial a r V B)) :
    ∃ τ > (0:ℝ), ∃ P, Cell Ω B P μ p ρ γ (Icc 0 τ) ∧ Material.velocity P 0 = V := by
  have k := (closedBall_subset_closedBall (by linarith : 4*R ≤ 5*R)).trans m
  obtain ⟨T,pT,w,d⟩ := q
  obtain ⟨τ,h,g,f,y⟩ := recover gas r pT d (cutoff a r).contDiff
    (cutoff a r).hasCompactSupport (fun _ hx => (cutoff a r).one_of_mem_closedBall hx)
    (fun _ hx => (side_analytic o s (k hx)).contDiffAt)
    (fun _ hx => s.curl _ (k hx)) (fun _ hx => s.div _ (k hx))
    (initial_eq a r V B) l
  have n : ball a (3*R) ⊆ Ω :=
    (ball_subset_ball (by linarith : 3*R ≤ 4*R)).trans (ball_subset_closedBall.trans k)
  obtain ⟨P,j,b,_⟩ := g.realize f (convex_Icc _ _) isCompact_Icc
    (left_mem_Icc.mpr h.1.le) (uniqueDiffOn_Icc h.1) n s.cp y
    (l.trans (ball_subset_ball (by linarith)))
  exact ⟨τ,h.1,P,j,b⟩

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
