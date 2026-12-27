/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetTest

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

def energy (m : Fin 6 → ℝ) : Weight := fun i z => Collision.H (m i) z.2.2

def momentum (e : Space) : Weight := fun _ z => ⟪e,z.2.2⟫

def pp : ℝ × Point →L[ℝ] Space := (ContinuousLinearMap.snd ℝ Space Space).comp
  (ContinuousLinearMap.snd ℝ ℝ Point)

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D B : Flight.Field)
include pm in
theorem smooth_energy (i : Fin 6) : ContDiff ℝ 1 (energy m i) := by
  have h := pm i
  exact (contDiff_const.add (pp.contDiff.norm_sq (𝕜 := ℝ))).sqrt (by intro z; positivity)

include pm in
theorem energy_stream (i : Fin 6) (z : ℝ × Point) :
    stream m q D B (energy m) i z = q i * ⟪D.val z.1 z.2.1,V (m i) z.2.2⟫ := by
  have h := pm i
  have d := ((hasFDerivAt_const ((m i)^2) z).add (pp.hasFDerivAt.norm_sq)).sqrt
    (by dsimp; positivity)
  unfold stream energy
  change fderiv ℝ (fun y => Real.sqrt ((m i)^2 + ‖pp y‖^2)) z _ = _
  simp only [Pi.add_apply] at d
  rw [d.fderiv]
  rw [zero_add]
  change (1 / (2 * Collision.H (m i) z.2.2)) * ((2:ℕ) • ⟪z.2.2,
    q i • (D.val z.1 z.2.1 + cross (V (m i) z.2.2) (B.val z.1 z.2.1))⟫) = _
  rw [real_inner_smul_right,inner_add_right,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show ⟪z.2.2,cross (V (m i) z.2.2) (B.val z.1 z.2.1)⟫ = 0 by
    have j := inner_cross_left_self (V (m i) z.2.2) (B.val z.1 z.2.1)
    rw [V,real_inner_smul_left] at j
    exact (mul_eq_zero.mp j).resolve_left (inv_ne_zero (Collision.H_pos h _).ne')]
  rw [V,real_inner_smul_right,real_inner_comm,Collision.H]
  ring

theorem momentum_stream (e : Space) (i : Fin 6) (z : ℝ × Point) :
    stream m q D B (momentum e) i z = ⟪e,(Flight.force (m i) (q i) D B z.1 z.2).2⟫ := by
  unfold stream
  change fderiv ℝ ((innerSL ℝ e).comp pp) z _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem electric_read (y : Fiber) (v : Space) :
    (inner ℂ y (electric v)).re = ⟪readE y,v⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,electric,readE,RCLike.inner_apply]

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
