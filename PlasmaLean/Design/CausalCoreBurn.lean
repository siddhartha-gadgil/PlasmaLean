/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.TiltedWallPulse
public import PlasmaLean.Theory.Contract.PulseGain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Protected collisional burn, cold material trace, and whole-load absorbed gain

Kinetic and Maxwell energy fluxes on a shrinking light cone give a difference
inequality. On its exact hot region the integrated primary source is the
homogeneous source. Existence of the smooth transition solution and
energy-momentum matching are addressed in the accompanying manuscript. -/

public section
namespace PlasmaLean.Design.CausalCoreBurn

open MeasureTheory Set

/-- Squared difference energy cannot appear inside a backward cone with zero initial data.
The physical cone estimate uses particle speeds at most c and the Maxwell flux bound. -/
theorem cone_equality {F dF : ℝ → ℝ} {k T : ℝ} (initial : F 0 = 0)
    (cont : ContinuousOn F (Icc 0 T)) (der : ∀ t ∈ Ioo 0 T, HasDerivAt F (dF t) t)
    (estimate : ∀ t ∈ Ioo 0 T, dF t ≤ k * F t) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hn : 0 ≤ F t) : F t = 0 := by
  have h := Stability.TiltedWallPulse.energy_comparison cont der estimate ht
  rw [initial, zero_mul] at h
  exact le_antisymm h hn

/-- A uniform initial difference of order `1 / ell` stays below the tube for
continuous dependence as long as the high-order comparison estimate holds. -/
theorem comparison_clearance {F dF : ℝ → ℝ} {k T ell A radius : ℝ}
    (hk : 0 ≤ k) (hA : 0 ≤ A) (he : 0 < ell) (init : F 0 ≤ A / ell)
    (cont : ContinuousOn F (Icc 0 T)) (der : ∀ t ∈ Ioo 0 T, HasDerivAt F (dF t) t)
    (estimate : ∀ t ∈ Ioo 0 T, dF t ≤ k * F t) (small : A * Real.exp (k * T) < radius * ell)
    {t : ℝ} (ht : t ∈ Icc 0 T) : F t < radius := by
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)
  calc
    _ ≤ F 0 * Real.exp (k * t) := Stability.TiltedWallPulse.energy_comparison cont der estimate ht
    _ ≤ A / ell * Real.exp (k * T) := mul_le_mul init e (Real.exp_pos _).le (div_nonneg hA he.le)
    _ < _ := by rwa [div_mul_eq_mul_div, div_lt_iff₀ he]

/-- A 1-Lipschitz radial coordinate on the tube bounds the full backward causal region. -/
theorem core_backwards {X : Type*} [PseudoMetricSpace X] (r : X → ℝ) (point foot : X)
    {ell c T : ℝ} (lip : r foot ≤ r point + dist foot point) (path : dist foot point ≤ c * T)
    (start : r point ≤ 0.65 * ell) (clearance : c * T < 0.05 * ell) : r foot < 0.70 * ell := by
  linarith only [lip, path, start, clearance]

/-- A reflected or transmitted causal path cannot connect the tritium support to
this material edge within the burn interval. The same estimate protects the 0.8 collar. -/
theorem edge_backwards {X : Type*} [PseudoMetricSpace X] (r : X → ℝ) (point foot : X)
    {ell c T : ℝ} (lip : r point ≤ r foot + dist foot point) (path : dist foot point ≤ c * T)
    (edge : 0.8 * ell ≤ r point) (clearance : c * T < 0.05 * ell) : 0.75 * ell < r foot := by
  linarith only [lip, path, edge, clearance]

/-- This explicit length in metres suffices for both geometric margins through 6.2 seconds. -/
theorem geometric_scale {ell T : ℝ} (he : 4e10 ≤ ell) (hT : T ≤ 6.2) :
    299792458 * T < 0.05 * ell := by linarith only [he, hT]

/-- Integrate the actual time-integrated event density over a protected subset of the vessel.
Reactions elsewhere add a nonnegative contribution. -/
theorem protected_events {X : Type*} [MeasurableSpace X] (μ : Measure X) (core : Set X)
    (Y : X → ℝ) (hm : MeasurableSet core) (hi : Integrable Y μ) (h0 : 0 ≤ᵐ[μ] Y)
    {density : ℝ} (same : EqOn Y (fun _ => 0.04 * density) core) :
    μ.real core * (0.04 * density) ≤ ∫ x, Y x ∂μ := by
  have h := setIntegral_le_integral (s := core) hi h0
  rw [setIntegral_congr_fun hm same, setIntegral_const, smul_eq_mul] at h
  exact h

/-- At the local four-percent gate, more than three percent of the entire original
tritium inventory has reacted. The cold collar initially contains deuterium only. -/
theorem whole_tritium {unit loaded events : ℝ} (hu : 0 < unit)
    (init : loaded ≤ 0.75 ^ 2 * unit) (core : 0.04 * 0.65 ^ 2 * unit ≤ events) :
    0.03 * loaded < events := by linarith only [hu, init, core]

/-- Cold singly charged deuterons and electrons at 0.1 keV and 10¹³/m³ each.
One-way isotropic incident kinetic power uses the speed-of-light ceiling. -/
theorem cold_incidence {Q meanD meanE : ℝ} (hD : meanD ≤ 3 * 0.1) (he : meanE ≤ 3 * 0.1)
    (wall : Q ≤ (1e13 * (1.602176634e-16 : ℝ) * 299792458 / 4) * (meanD + meanE)) :
    Q < 73000 := by linarith only [wall, hD, he]

/-- Whole-vessel absorbed gain counts the entire smooth transition and even the cold
startup heat against nuclear mass-difference energy actually released. `unit` is the
hot reference density times the radius-one torus volume times joules per keV. -/
theorem absorbed_goal {unit out start sustain : ℝ} (hu : 0 < unit)
    (nuclear : 17500 * 0.04 * 0.65 ^ 2 * unit ≤ out) (positive : 0 < start)
    (paid : start ≤ (94 * 0.75 ^ 2 + 0.6 * (1e13 / 5e19) * 1.00034 ^ 2) * unit)
    (heater : sustain = 0) {maintained : Prop} (hm : maintained) (net : ℝ) :
    (Contract.PulseGoal.absorbedGain 5.59 (by norm_num)).Met maintained out start sustain net := by
  refine ⟨hm, positive.le, by linarith only [heater], by linarith only [positive, heater], ?_⟩
  linarith only [hu, nuclear, paid, heater]

end PlasmaLean.Design.CausalCoreBurn
