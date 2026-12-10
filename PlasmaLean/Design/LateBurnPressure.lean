/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CoupledCollisionalBurn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # A sustained pressure bound just before the four-percent burn gate

All population moments are counted per initial D–T pair. The N-258
rest-frame four-species source with zero conditional emission dipole
supplies the charged-energy floor. The accepted microscopic peak bounds
how far the burn fraction can fall when stepping backward from the gate. -/

public section
noncomputable section

namespace PlasmaLean.Design.LateBurnPressure

open MeasureTheory Set

/-- An affine minorant for K−p·v/2 in keV on the whole positive mass
shell for an electron of rest energy at most 512 keV. -/
theorem electron_defect_affine {m K : ℝ} (hm : 0 < m) (hM : m ≤ 512) (hK : 0 ≤ K) :
    0.04 * K - 0.43 ≤ K ^ 2 / (2 * (m + K)) := by
  calc
    _ ≤ K ^ 2 / (2 * (512 + K)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (1.84 * K - 40.1)]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) (by linarith)

/-- Integrate the affine mass-shell minorant against the initial electron
probability. The 22.5 keV initial mean floor follows from K≥p·v/2 at 15 keV. -/
theorem initial_electron_defect {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℝ} (K d : X → ℝ) (hm : 0 < m) (hM : m ≤ 512)
    (ik : Integrable K μ) (id : Integrable d μ) (hK : ∀ᵐ x ∂μ, 0 ≤ K x)
    (shell : ∀ᵐ x ∂μ, d x = K x ^ 2 / (2 * (m + K x)))
    (mean : 22.5 ≤ ∫ x, K x ∂μ) : 0.47 ≤ ∫ x, d x ∂μ := by
  have ia : Integrable (fun x => 0.04 * K x - 0.43) μ :=
    (ik.const_mul _).sub (integrable_const _)
  have h := integral_mono_ae ia id (by
    filter_upwards [hK, shell] with x hx eq
    rw [eq]
    exact electron_defect_affine hm hM hx)
  rw [integral_sub (ik.const_mul _) (integrable_const _), integral_const_mul, integral_const] at h
  simp [Measure.real] at h
  linarith only [h, mean]

/-- A pointwise derivative ceiling on a true time interval controls the
burn fraction averaged over that interval. The triangle comparison retains
half the loss incurred by applying the left endpoint pointwise. -/
theorem late_integral {a T speed : ℝ} (b db : ℝ → ℝ) (ha : a < T)
    (cont : ContinuousOn b (Icc a T)) (diff : ∀ t ∈ Ioo a T, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo a T, db t ≤ speed) :
    (T - a) * (b T - speed * (T - a) / 2) ≤ ∫ t in a..T, b t := by
  have lower (t : ℝ) (ht : t ∈ Icc a T) : b T - speed * (T - t) ≤ b t := by
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, hc, slope⟩ := exists_hasDerivAt_eq_slope b db hlt
      (cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs => diff s ⟨ht.1.trans_lt hs.1, hs.2⟩)
    have h := rate c ⟨ht.1.trans_lt hc.1, hc.2⟩
    rw [slope] at h
    linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp h]
  have affine : Continuous (fun t : ℝ => b T - speed * (T - t)) := by fun_prop
  have hc : ContinuousOn b (uIcc a T) := by simpa [uIcc_of_le ha.le] using cont
  have deriv (t : ℝ) : HasDerivAt (fun x : ℝ => b T * x + speed / 2 * (T - x) ^ 2)
      (b T - speed * (T - t)) t := by
    convert ((hasDerivAt_id t).const_mul (b T)).add
      ((((hasDerivAt_id t).const_sub T).pow 2).const_mul (speed / 2)) using 1
    · rfl
    · simp
      ring
  have h := intervalIntegral.integral_mono_on (μ := volume) ha.le (affine.intervalIntegrable a T)
    hc.intervalIntegrable lower
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (affine.intervalIntegrable _ _)] at h
  linarith only [h]

/-- The all-angle newborn defect and energy-matched gain bounds of N-258
combine up to the first four-percent crossing. The sharper sum leaves the
margin needed for an integrated pressure test. -/
theorem charged_defect_bound {b defect : ℝ} (hb : b ≤ 0.04)
    (components : defect ≤ 2 * 7.62 + 2.04 * 0.005 + 6.1 * b) : defect < 15.5 := by
  linarith

/-- SI pressure from the charged-species energy and defect ledger when
two initial electron thermal corrections contribute at least 0.47 keV each. -/
theorem local_pressure {b p U defect : ℝ} (hb : 0 ≤ b)
    (energy : 90.94 + 3020 * b ≤ U) (dh : defect ≤ 15.5)
    (physical : p = 5340.58878 * (U - defect)) :
    5340 * (90.94 + 3020 * b - 15.5) ≤ p := by
  rw [physical]
  linarith

/-- On the last ten milliseconds the actual average isotropic pressure
is above 1.04 MPa. Inputs include the accepted full-kernel rate ceiling,
the local energy/pressure ledger and an actual interval ending at the gate. -/
theorem ten_millisecond_pressure {a T : ℝ} (b db p : ℝ → ℝ) (length : T - a = 0.01)
    (gate : b T = 0.04) (continuousBurn : ContinuousOn b (Icc a T))
    (diff : ∀ t ∈ Ioo a T, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo a T, db t ≤ 0.09) (ip : IntervalIntegrable p volume a T)
    (energy : ∀ t ∈ Icc a T, 5340 * (90.94 + 3020 * b t - 15.5) ≤ p t) :
    1040000 < (∫ t in a..T, p t) / (T - a) := by
  have ha : a < T := by linarith
  have bi := late_integral b db ha continuousBurn diff rate
  rw [gate, length] at bi
  have hc : ContinuousOn b (uIcc a T) := by
    simpa [uIcc_of_le ha.le] using continuousBurn
  have ib := hc.intervalIntegrable (μ := volume)
  have ineq := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => 5340 * ((90.94 - 15.5) + 3020 * b t)) ha.le
    (((intervalIntegrable_const.add (ib.const_mul 3020)).const_mul 5340)) ip
    (fun t ht => by linarith only [energy t ht])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (ib.const_mul 3020),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, length] at ineq
  rw [length]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.01)).mpr
  linarith only [ineq, bi]

end PlasmaLean.Design.LateBurnPressure
