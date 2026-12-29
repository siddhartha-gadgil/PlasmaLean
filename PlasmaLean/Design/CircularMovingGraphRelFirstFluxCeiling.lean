/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxFuel

/-! # Speed and kinetic-energy support estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {μ : Measure Space} {m U C : ℝ}

variable {d v : ℝ} {x : Space}

theorem shell_speed (p : 0 < m) (x : Space) :
    speed m x ^ 2 = 1 - (m / (m + shellK m x))^2 := by
  have b := add_pos_of_pos_of_nonneg p (shellK_nonneg m x)
  rw [speed,Profile.speedVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr b.le),
    mul_pow, shell_id (m:=m)]
  field_simp
  ring

theorem speed_cap (p : 0 < d) (q : d ≤ m) (h : shellK m x ≤ C) (j : 0 ≤ v)
    (u : 1 - (d/(d+C))^2 ≤ v^2) : speed m x ≤ v := by
  have b := shellK_nonneg m x
  have c := b.trans h
  have a := p.trans_le q
  have r : d/(d+C) ≤ m/(m+shellK m x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul q h b a.le]
  apply (sq_le_sq₀ (norm_nonneg _) j).mp
  change speed m x ^ 2 ≤ v ^ 2
  rw [shell_speed a]
  exact (sub_le_sub_left (pow_le_pow_left₀ (by positivity) r 2) 1).trans u

theorem shell_pressure_bound (p : 510 ≤ m) (h : shellK m x ≤ 34) :
    shellK m x ≤ 1.034 * pressureAt m (shellK m x) := by
  have b := shellK_nonneg m x
  have a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 510) p
  rw [pressureAt,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 2*(m + shellK m x) ≤ 1.034 * (2*m + shellK m x) by linarith only [p,h]) b]

theorem energy_int (w : MomentumLaw μ m U) (h : ∀ᵐ x ∂μ, shellK m x ≤ C) :
    Integrable (shellK m) μ := by
  let : IsFiniteMeasure μ := w.finite
  apply Integrable.of_bound (by unfold shellK; fun_prop) C
  exact h.mono fun x v => (Real.norm_of_nonneg (shellK_nonneg m x)).trans_le v

theorem power_int (w : MomentumLaw μ m U) (p : 0 < m)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ C) :
    Integrable (fun x => shellK m x * speed m x) μ :=
    (energy_int w h).mul_bdd w.integrable.norm.aestronglyMeasurable (c:=1)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ speed m x from norm_nonneg _)]
        exact (shell_bounds p x).2)

theorem power_upper (w : MomentumLaw μ m U) (p : 0 < m)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ C) (s : ∀ᵐ x ∂μ, speed m x ≤ v) :
    power μ m ≤ (∫ x, shellK m x ∂μ) * v := by
  have i := energy_int w h
  have z := power_int w p h
  rw [power,← integral_mul_const]
  exact integral_mono_ae z (i.mul_const _) (s.mono fun x e =>
    mul_le_mul_of_nonneg_left e (shellK_nonneg m x))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
