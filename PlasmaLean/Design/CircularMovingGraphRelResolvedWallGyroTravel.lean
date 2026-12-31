/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroLived

/-! # Reading an occupation bound at every time of a trajectory -/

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

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

/-- Allow the drift to cancel along a single history. -/
def rise (χ : Space → ℝ) (z : Book) (a : I) :=
  χ (particlePosition z a) - χ (z first).2.1

theorem correction_size (o : Cuts.Regular D) (q : Process D y i Q)
    (h : u ∈ tests y i) (c : Continuous χ) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |u.1 z - χ z.2.1| ≤ C) :
    ∀ᵐ z ∂Q, ∀ a : I,
      |rise χ z a - (u.1 (travel z a) - u.1 (z first))| ≤ 2 * C := by
  have f := ((Process.regularity o h).1.sub (c.comp continuous_snd.fst)).abs
  filter_upwards [active_bound o q f e, q.histories, WallTail.ends q] with z m g w a
  by_cases r : (z first).1 = (z last).1
  · obtain ⟨_, _, j, l, s, _⟩ := g
    have t : travel z a = z first := by
      rcases le_or_gt (a:ℝ) (z first).1 with t|t
      · exact l _ ⟨a.property.1, t⟩
      obtain ⟨v, u⟩ := w.1 (left_mem_Icc.mpr j)
      rw [s _ ⟨r.ge.trans t.le, a.property.2⟩, ← s _ ⟨r.ge, u⟩]
      exact l _ ⟨v, le_rfl⟩
    simp [rise, particlePosition, t, p]
  have b : |u.1 (z first) - χ (z first).2.1| ≤ C := by
    rw [← w.2]
    exact m r _ clockZero.property
  have d : |u.1 (travel z a) - χ (travel z a).2.1| ≤ C := m r _ a.property
  rw [rise, particlePosition, abs_le]
  constructor <;> linarith only [(abs_le.mp b).1, (abs_le.mp b).2, (abs_le.mp d).1, (abs_le.mp d).2]

theorem trajectory (o : Cuts.Regular D) (q : Process D y i Q)
    (h : u ∈ tests y i) (c : Continuous χ) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |u.1 z - χ z.2.1| ≤ C) :
    ∀ᵐ z ∂Q, ∀ a : I, |rise χ z a| ≤ 2 * C + |along u.2.1 0 a z| + |centered u a z| := by
  filter_upwards [correction_size o q h c p e, (q.equation _ h).2, WallTail.ends q] with z d j w a
  have eq : centered u a z =
      u.1 (travel z a) - u.1 (z first) - along u.2.1 0 a z := by
    rw [centered, j.1, j.1, compensatedAt, compensatedAt]
    rw [show (clockZero:ℝ) = 0 from rfl, w.2,
      show along u.2.1 0 0 z = 0 by simp [along] ]
    ring
  rw [eq]
  have f := abs_sub_abs_le_abs_sub (u.1 (travel z a) - u.1 (z first)) (along u.2.1 0 a z)
  linarith only [f, (abs_sub_abs_le_abs_sub _ _).trans (d a)]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
