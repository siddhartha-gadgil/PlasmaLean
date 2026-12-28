/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMaskedData
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellPair

/-! # A smooth axial restriction and its derivative support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) (T : ℝ)

def shield (x : Space) :=
  smoothTransition (T+2-c.axial x) * smoothTransition (T+2+c.axial x)

theorem shield_smooth : ContDiff ℝ ∞ (shield c T) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have e : ContDiff ℝ ∞ c.axial := by unfold Coordinates.axial; fun_prop
  exact (h.comp (contDiff_const.sub e)).mul (h.comp (contDiff_const.add e))

theorem shield_range (x : Space) : shield c T x ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem shield_bound (x : Space) : |shield c T x| ≤ 1 :=
  (abs_of_nonneg (shield_range c T x).1).trans_le (shield_range c T x).2

theorem shield_inside {x : Space} (h : |c.axial x| ≤ T+1) :
    shield c T x = 1 := by
  rw [shield,smoothTransition.one_of_one_le (by linarith [(abs_le.mp h).2]),
    smoothTransition.one_of_one_le (by linarith [(abs_le.mp h).1]),one_mul]

theorem shield_support {x : Space} (h : shield c T x ≠ 0) : |c.axial x| < T+2 := by
  apply abs_lt.mpr
  constructor
  · by_contra! z
    apply h
    rw [shield,smoothTransition.zero_of_nonpos (show T+2+c.axial x ≤ 0 by linarith),mul_zero]
  by_contra! z
  apply h
  rw [shield,smoothTransition.zero_of_nonpos (show T+2-c.axial x ≤ 0 by linarith),zero_mul]

theorem shield_deriv {x : Space} (h : fderiv ℝ (shield c T) x ≠ 0) :
    shield c T x ≠ 0 ∧ T+1 < |c.axial x| := by
  constructor
  · intro q
    have m : IsLocalMin (shield c T) x :=
      Eventually.of_forall fun y => q.trans_le (shield_range c T y).1
    exact h m.fderiv_eq_zero
  by_contra! z
  have m : IsLocalMax (shield c T) x :=
    Eventually.of_forall fun y => (shield_range c T y).2.trans_eq (shield_inside c T z).symm
  exact h m.fderiv_eq_zero
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
