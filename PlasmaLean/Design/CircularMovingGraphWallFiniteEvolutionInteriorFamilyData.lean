/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyEnergy

/-! # Continuous launch data for a fixed velocity sublevel -/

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

/-- The relative topology is pointwise convergence. No derivative
appears in the topology, only in the common sublevel hypothesis. -/
abbrev Velocities (a : Space) (R L : ℝ) :=
  {V : Space → Space // ContDiff ℝ ∞ V ∧ tsupport V ⊆ ball a R ∧ h8Sq V ≤ L}

theorem Velocities.compact (v : Velocities a R L) : HasCompactSupport v.val :=
  (isCompact_closedBall a R).of_isClosed_subset (isClosed_tsupport _)
    (v.property.2.1.trans ball_subset_closedBall)

def origin (a : Space) (R : ℝ) (l : 0 ≤ L) : Velocities a R L :=
  ⟨0,contDiff_const,by simp,by simpa⟩

/-- The equilibrium field contributes its full cutoff energy, however
large it is. L limits only the squared H⁸ norm of velocity. -/
def ceiling (μ ρ : ℝ) (a : Space) (r : 0 < R) (B : Space → Space) (L : ℝ) :=
  μ * ρ * L + h8Sq ((cutoff a r : Space → ℝ) • B)

variable (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω)

def lift (v : Velocities a R L) :
    Sublevel (metric μ p ρ γ) (ceiling μ ρ a r B L) :=
  ⟨initial a r v.val B,initial_smooth o s r m v.property.1,initial_compact _ _ _ _,by
    rw [expansion μ p ρ γ r v.property.2.1]
    exact add_le_add_left (mul_le_mul_of_nonneg_left v.property.2.2
      (mul_pos gas.vacuum gas.mass).le) _⟩

theorem lift_continuous :
    Continuous (lift gas o s r m (L := L)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro y
  apply continuous_pi
  rintro (_|i|i)
  · change Continuous (fun _ : Velocities a R L => cutoff a r y * (1-1))
    exact continuous_const
  · change Continuous (fun v : Velocities a R L => cutoff a r y * v.val y i)
    exact continuous_const.mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      ((continuous_apply y).comp continuous_subtypeVal))
  change Continuous (fun _ : Velocities a R L => cutoff a r y * B y i)
  exact continuous_const

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
