/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinVariation
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinIdentification

/-! # A grey transfer coefficient from the measured brightness response -/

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

variable (c : Rel.Control) {F : Space → ℝ} {N M t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)

theorem clipped_response : Continuous (fun t => response c (Grey.clip t)) :=
  (response_continuous c).comp_continuous (show Continuous Grey.clip by unfold Grey.clip; fun_prop)
    Grey.clip_mem

/-- The source function in energy per initial electron with N modes
per electron and the incident brightness flat across those modes. -/
def source (N t : ℝ) := N * Einstein.temperature c t

/-- The one-band approximation uses an isotropic, flat brightness
closure at every spacetime point. Emission and absorption are the
integrated classical moments under this closure. -/
def transfer (N : ℝ) (cf : Continuous F) : Grey.Medium where
  emission t z := Gyro.gross c (Grey.clip t) * F z
  rate t z := response c (Grey.clip t) * F z / N
  cj := ((Grey.clipped_gross c).comp continuous_fst).mul (cf.comp continuous_snd)
  ca := (((clipped_response c).comp continuous_fst).mul (cf.comp continuous_snd)).div_const _

theorem emitted (N : ℝ) (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).emission t z = Gyro.gross c t * F z := by
  simp only [transfer,Grey.clip_id h]

theorem rate (N : ℝ) (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).rate t z = response c t * F z / N := by
  simp only [transfer,Grey.clip_id h]

include p lo

theorem lower (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    1.6/N ≤ (transfer c N cf).rate t z := by
  rw [rate c cf N h]
  exact div_le_div_of_nonneg_right ((by norm_num : (1.6:ℝ) ≤ 0.4*4).trans
    (mul_le_mul (response_bounds c h).1 (lo z) (by norm_num) (response_pos c h).le)) p.le

include hi in
theorem upper (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (transfer c N cf).rate t z ≤ 0.43*M/N := by
  rw [rate c cf N h]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (response_bounds c h).2 (hi z) (le_trans (by norm_num) (lo z)) (by norm_num)) p.le

theorem controlled : Regime (transfer c N cf) (source c N) (14*N^2) (21.1*N) := by
  refine ⟨by positivity,?_,?_,?_,⟨fun t => N * Einstein.speed c t,?_⟩⟩
  · intro t ht
    unfold source
    rw [mul_comm 21.1]
    exact ⟨mul_pos p (temperature_pos c ht),
      mul_le_mul_of_nonneg_left (temperature_bounds c ht).2.le p.le⟩
  · exact fun _ ht z => lt_of_lt_of_le (by positivity) (lower c cf p lo ht z)
  · intro t ht z
    rw [rate c cf N ht,emitted c cf N ht,source,← mul_assoc,div_mul_cancel₀ _ p.ne',
      ← emission_from_temperature c ht]
    ring
  intro t ht
  refine ⟨(temperature_rate c ht).const_mul N,?_⟩
  intro z
  rw [abs_mul,abs_of_pos p]
  calc
    _ ≤ N*22.4 := mul_le_mul_of_nonneg_left
      ((temperature_slope c ht).trans (by norm_num)) p.le
    _ = 1.6/N*(14*N^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (lower c cf p lo ht z) (by positivity)

include hi in
theorem debit (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    |(transfer c N cf).loss (source c N 0) t z| ≤ 6.02*M*N := by
  calc
    _ ≤ _ := (controlled c cf p lo).loss_bound h z
    _ ≤ 0.43*M/N * (14*N^2) :=
      mul_le_mul_of_nonneg_right (upper c cf p lo hi h z) (by positivity)
    _ = 6.02*M*N := by field_simp; ring

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
