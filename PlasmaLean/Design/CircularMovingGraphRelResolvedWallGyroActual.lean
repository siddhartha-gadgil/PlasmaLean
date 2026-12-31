/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroVariation

/-! # Correction at the momentum of each observed particle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

variable {f g : Space → ℝ} {X Y : Space → Space} {k s w : ℝ}
open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}
variable {A₁ A₂ : Space}

def shiftVector (i : Fin 4) (α r k : ℝ) (X Y : Space → Space) (z : Kinetic.State) :=
  vector (alongNormal i α r k) (alongCross i α r k) X Y z

theorem shiftVector_eq (i : Fin 4) (α r k : ℝ) (X Y : Space → Space) (z : Kinetic.State) :
    shiftVector i α r k X Y z = combine (ratio i α r k z.2.2) (X z.2.1) (Y z.2.1) := rfl

theorem Frame.endpoint (h : Frame k b n (X z.2.1) (Y z.2.1)) (q : Rate y i α)
    (a : 0 < α) (u : 0 < r) :
    |⟪z.2.2, shiftVector i α r k X Y z⟫| ^ 2 ≤ spanSq y i z b n := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2).trans ?_
  rw [mul_pow]
  exact h.reach q a u z

theorem Frame.angular (h : Frame k b n (X z.2.1) (Y z.2.1)) (q : Rate y i α)
    (a : 0 < α) (u : 0 < r) :
    |variance y i z (shiftVector i α r k X Y z)| ≤ |damping y i z| * spanSq y i z b n :=
  (variance_abs ..).trans (mul_le_mul_of_nonneg_left (h.reach q a u z) (abs_nonneg _))

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
