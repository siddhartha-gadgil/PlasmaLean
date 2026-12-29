/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseBarrier
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseNearby

/-! # Inverse-frequency source, absorption and launch stock -/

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
open scoped ContDiff ENNReal


namespace Brightness

open Bath.Burn.Rel.Einstein Grey
namespace Tint

open Bath

variable (c : Rel.Control) {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 2 ≤ F z)

theorem clipped_rate : Continuous (fun t => Hue.rate c (Grey.clip t)) :=
  (Hue.rate_continuous c).comp_continuous (show Continuous Grey.clip by unfold Grey.clip; fun_prop)
    Grey.clip_mem

/-- The field argument is the SI magnitude, in tesla. -/
def transfer (N : ℝ) (cf : Continuous F) : Medium where
  emission t z := Gyro.gross c (Grey.clip t) * (F z)^2
  rate t z := Hue.rate c (Grey.clip t) * F z / N
  cj := by
    change Continuous (fun w : ℝ × Space => Gyro.gross c (Grey.clip w.1) * (F w.2)^2)
    apply Continuous.mul
    · exact (Grey.clipped_gross c).comp continuous_fst
    fun_prop
  ca := (((clipped_rate c).comp continuous_fst).mul (cf.comp continuous_snd)).div_const _

def source (N : ℝ) (F : Space → ℝ) (t : ℝ) (z : Space) :=
  N * F z * Hue.localTemp c t

def seed (N : ℝ) (F : Space → ℝ) := source c N F 0

include cf in
theorem seed_continuous (N : ℝ) : Continuous (seed c N F) :=
  (continuous_const.mul cf).mul continuous_const

theorem emitted (N : ℝ) (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).emission t z = Gyro.gross c t * (F z)^2 := by
  simp only [transfer,Grey.clip_id h]

theorem rate (N : ℝ) (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).rate t z = Hue.rate c t * F z / N := by
  simp only [transfer,Grey.clip_id h]

include p

theorem balance (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).emission t z = (transfer c N cf).rate t z * source c N F t z := by
  rw [emitted c cf N h,rate c cf N h,← Hue.balance c h,source]
  field_simp

include lo

theorem positive (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    0 < (transfer c N cf).rate t z := by
  rw [rate c cf N h]
  exact div_pos (mul_pos (Hue.rate_pos c h) (lt_of_lt_of_le (by norm_num) (lo z))) p

theorem source_bounds (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    source c N F t z ∈ Ioo (18*N) (21*N*F z) := by
  have y := Hue.temp_bounds c h
  have a : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  have d := mul_lt_mul_of_pos_left y.1 (mul_pos p a)
  have e := mul_lt_mul_of_pos_left y.2 (mul_pos p a)
  unfold source
  exact ⟨by linarith only [d,mul_le_mul_of_nonneg_left (lo z) p.le],by linarith only [e]⟩

theorem seed_bounds {z : Space} (w : N*F z ≤ 0.04) :
    seed c N F z ∈ Ioo (30*N) 0.64 := by
  have a : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  have d := mul_lt_mul_of_pos_left (Hue.initial_temp c).1 (mul_pos p a)
  have e := mul_lt_mul_of_pos_left (Hue.initial_temp c).2 (mul_pos p a)
  unfold seed source
  exact ⟨by linarith only [d,mul_le_mul_of_nonneg_left (lo z) p.le],by linarith only [e,w]⟩


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
