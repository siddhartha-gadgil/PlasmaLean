/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPhase

/-! # Removing the boundary of the causal wedge -/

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

theorem not_characteristic : ∀ᵐ y : Spacetime, y.fst ≠ |c.axial y.snd| := by
  have s : ∀ᵐ z ∂(volume : Measure Space).prod (volume : Measure ℝ),
      z.2 ≠ |c.axial z.1| := by
    have m : Measurable (fun p : Space × ℝ => |c.axial p.1|) := by
      unfold Coordinates.axial
      fun_prop
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd m).compl).mpr
    filter_upwards with x
    simp [ae_iff]
  have v := Measure.measurePreserving_swap.quasiMeasurePreserving.ae s
  rw [← Measure.volume_eq_prod] at v
  exact (WithLp.volume_preserving_ofLp ℝ Space).quasiMeasurePreserving.ae v

def Quiet (t : ℝ) (A : Set Space) (U : Spacetime → Values) (W : SpaceSlots) :=
  ∀ᵐ x ∂region t A, x.fst < |c.axial x.snd| → |c.axial x.snd| ≤ T+2 →
    fieldGap c r U x = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, W i x p = 0

theorem Quiet.phase (q : Quiet c r t A U W) (u : ∀ i, LimitBox C (W i))
    (o : ∀ i x p, p ∉ closedBall (0:Space) L → W i x p = 0) (i : Fin 6) (R : ℝ) :
    ∀ᵐ y ∂phaseMeasure t R A, |c.axial y.1.snd| ≤ T+2 →
      W i y.1 y.2 = interiorPhase c W i (Rotate.change c y) := by
  have k : MeasurableSet {y : XP | |c.axial y.1.snd| ≤ T+2} :=
    measurableSet_le (show Measurable (fun y : XP => |c.axial y.1.snd|) by
      unfold Coordinates.axial
      fun_prop) measurable_const
  have m := measurableSet_eq_fun (u i).1
    (((phase_discrepancy c u o T).meas i).comp (Rotate.change c).measurable)
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · convert k.compl.union m using 1
    ext x
    simp [imp_iff_not_or,Function.uncurry]
  filter_upwards [q,ae_restrict_of_ae (not_characteristic c)] with x h n
  by_cases a : |c.axial x.snd| ≤ T+2
  · rcases lt_or_gt_of_ne n with j|j
    · filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_closedBall).mp
        ((h j a).2 i))] with p hp _
      rw [interior_value,ite_eq_right j.not_gt]
      by_cases b : p ∈ closedBall (0:Space) L
      · exact hp b
      exact o i x p b
    filter_upwards with p _
    rw [interior_value,ite_eq_left j]
  exact ae_of_all _ fun _ b => (a b).elim

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
