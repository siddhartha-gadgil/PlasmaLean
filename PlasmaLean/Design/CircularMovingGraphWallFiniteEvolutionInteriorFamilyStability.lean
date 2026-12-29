/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyCompact

/-! # Uniform convergence of physical plasma variables through four spatial derivatives -/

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

/-- Simultaneous comparison of all seven physical components for
every time and spatial point. Coordinate words are ordered. -/
def Close (B : Space → Space) (P Q : ℝ → Space ≃ₜ Space) (τ ε : ℝ) :=
  ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc 0 τ, ∀ x : Space,
    |Limit.jet (physical B P t) i w x - Limit.jet (physical B Q t) i w x| < ε

variable (h : Branch Ω B μ p ρ γ a r L T C τ Z P) (c : ContinuousJets Z T)
include h c

theorem Branch.depend (v : Velocities a R L) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ b in 𝓝 v, Close B (P b) (P v) τ ε := by
  have p (z) (hz : z ∈ Icc 0 τ ×ˢ closedBall a (2*R)) : |z.1| < T := by
    rw [abs_of_nonneg hz.1.1]
    exact hz.1.2.trans_lt h.interval.2
  have k := compact_jet c v (isCompact_Icc.prod (isCompact_closedBall _ _)) p e
  filter_upwards [k] with b hb
  intro i w hw t ht x
  by_cases m : x ∈ closedBall a (2*R)
  · have n := isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith : 2*R < 3*R) m)
    rw [jet_equal ((h.inside b _ ht).eventuallyEq_of_mem n),
      jet_equal ((h.inside v _ ht).eventuallyEq_of_mem n)]
    exact hb i w hw (t,x) ⟨ht,m⟩
  have n := isClosed_closedBall.isOpen_compl.mem_nhds m
  rw [jet_equal ((h.fixed b _ ht).eventuallyEq_of_mem n),
    jet_equal ((h.fixed v _ ht).eventuallyEq_of_mem n),sub_self,abs_zero]
  exact e

/-- Stability at fixed density and on the original common time
interval. The initial kinetic cost approaches zero within a class
with a fixed squared H⁸ bound L. -/
theorem Branch.stability (gas : Gas μ p ρ γ) (j : ball a R ⊆ Ω) (l : 0 ≤ L)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ v : Velocities a R L, cost Ω μ ρ v.val < δ →
      ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc 0 τ, ∀ x : Space,
        |Limit.jet (physical B (P v) t) i w x - Limit.jet (quiet B t) i w x| < ε := by
  apply small_elim gas.vacuum gas.mass
  have q := (h.tendsto_origin gas j l).eventually (h.depend c _ e)
  filter_upwards [q] with v hv
  intro i w hw t ht x
  have b := hv i w hw t ht x
  rw [show physical B (P (origin a R l)) t = quiet B t from funext (h.zero l ht)] at b
  exact b

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
