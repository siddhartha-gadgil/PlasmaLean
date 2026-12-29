/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealGroup

/-! # Energy control of the physical motion, magnetic perturbation and sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

theorem embedded (x : s.V) : embed s pl a x = a⁻¹ • displacement s pl x := rfl

theorem graph (x : s.V) :
    form s L a x + (L^2)⁻¹ * ‖embed s pl a x‖^2 = L^3 * ‖x‖^2 / a^2 := by
  rw [embedded,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,form,← Dilated.graph pl]
  ring

theorem kinetic (ha : 0 < a) (z : s.V × Velocity v L) (t : ℝ) :
    ‖(solve e pl a t z).2‖^2 ≤ energy s L a z := by
  rw [← conservation e pl ha t z]
  exact le_add_of_nonneg_right (div_nonneg (potential_nonneg pl _) (sq_nonneg _))

private theorem adjust_norm (ha : 0 < a) (z : s.V × Velocity v L) :
    ‖(adjust a z).2‖^2 / a^2 = ‖z.2‖^2 := by
  rw [adjust_apply]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

theorem bulk (ha : 0 < a) (z : s.V × Velocity v L) (t : ℝ) :
    let y := solve e pl a t z
    ‖y.2‖^2 + strainNorm (permeability Gyro.epsVac) γ (p/a^2) (q/a^2)
      ‖Bcore e pl (index a) y.1‖ ‖Bmiddle e pl (index a) y.1‖ ‖Bwall e pl (index a) y.1‖
      ‖divCore e pl y.1‖ ‖divMiddle e pl y.1‖ ≤ energy s L a z := by
  have h := div_le_div_of_nonneg_right
    (Dilated.bulk e pl (idx_pos ha) (adjust a z) t) (sq_nonneg a)
  rw [← solve_eq e pl ha,add_div,adjust_norm ha,strain_eq _ _ _ _ _ _ ha,energy_eq ha] at h
  exact h

theorem surface (ha : 0 < a) (z : s.V × Velocity v L) (t : ℝ) :
    let y := solve e pl a t z
    ‖innerHeight e L y.1‖^2 + ‖outerHeight e L y.1‖^2 ≤
      4*C*pulsePermeability/L * a^2 * (energy s L a z - ‖y.2‖^2) := by
  intro y
  have h := Dilated.surface e pl (adjust a z) t
  rw [← solve_eq e pl ha] at h
  refine h.trans_eq ?_
  rw [← energy_eq ha,← adjust_norm ha y,← sub_div]
  change _ = _ * a^2 * ((_ - ‖(adjust a (solve e pl a t z)).2‖^2) / a^2)
  rw [mul_assoc _ (a^2),mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]

theorem increment (ha : 0 < a) (z : s.V × Velocity v L) (t r : ℝ) :
    ‖embed s pl a (solve e pl a t z).1 - embed s pl a (solve e pl a r z).1‖ ≤
      √(energy s L a z) * |t-r| := by
  have h := Dilated.increment e pl (adjust a z) t r
  have nn : 0 ≤ total s L (adjust a z) :=
    le_trans (sq_nonneg _) (speed e pl (adjust a z) t)
  rw [embedded,embedded,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← energy_eq ha,Real.sqrt_div nn,Real.sqrt_sq ha.le,div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr ha).le

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
