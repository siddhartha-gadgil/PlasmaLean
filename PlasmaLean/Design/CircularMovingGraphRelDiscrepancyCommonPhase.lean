/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabKinetic
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRigidity
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedShield

/-! # Wedge representatives for the six phase discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

/-- Select only the interior of the causal wedge. -/
def interiorPhase (W : SpaceSlots) (i : Fin 6) (z : Remove.Domain) :=
  if |z.2.1 2| < z.1 then Function.uncurry (W i) ((Rotate.change c).symm z) else 0

theorem interior_value (W : SpaceSlots) (i : Fin 6) (y : XP) :
    interiorPhase c W i (Rotate.change c y) =
      if |c.axial y.1.snd| < y.1.fst then W i y.1 y.2 else 0 := by
  rw [interiorPhase,MeasurableEquiv.symm_apply_apply]
  rfl

theorem phase_discrepancy (a : ∀ i, LimitBox C (W i))
    (u : ∀ i x p, p ∉ closedBall (0:Space) L → W i x p = 0) (T : ℝ) :
    Packet.Discrepancy T L C (interiorPhase c W) := by
  have p : 0 ≤ C := ((a 0).2 0 0).1.trans ((a 0).2 0 0).2
  refine ⟨p,fun i => ?_,fun i v _ => ?_,fun i v _ => ?_⟩
  · have j : Measurable (fun z : Remove.Domain => |z.2.1 2|) :=
      ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_snd)).abs.measurable
    exact Measurable.ite (measurableSet_lt j measurable_fst)
      ((a i).1.comp (Rotate.change c).symm.measurable) measurable_const
  · unfold interiorPhase
    split
    · exact (a i).2 _ _
    exact ⟨le_rfl,p⟩
  unfold interiorPhase
  split
  · intro l
    refine ⟨by assumption,?_⟩
    have m := momentum_norm c ((Rotate.change c).symm v)
    rw [MeasurableEquiv.apply_symm_apply] at m
    rw [m]
    exact mem_closedBall_zero_iff.mp (Classical.byContradiction fun b => l (u i _ _ b))
  simp

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
