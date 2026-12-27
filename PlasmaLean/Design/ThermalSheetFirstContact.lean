/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.FinitePulse
public import PlasmaLean.Theory.Kinetic.WallFirstFlight
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # First material contact from a sharp hot-to-vacuum interface

The field may jump at the interface. The one-sided velocity inequality only
requires a bounded impulse over elapsed time. The detector can be placed at
a finite positive standoff in the vacuum. -/

public section
noncomputable section
namespace PlasmaLean.Design.ThermalSheetFirstContact

open Set MeasureTheory Contract

/-- A differentiable particle path supported inside a moving closed region
has zero relative normal velocity whenever it touches the surface at an
interior time. The signed defining function is positive outside. -/
theorem confined_at_contact {d : ℝ → ℝ} {t w : ℝ} (path : HasDerivAt d w t)
    (touch : d t = 0) (inside : ∀ᶠ s in nhds t, d s ≤ 0) : w = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ path
  simpa [IsLocalMax, IsMaxFilter, touch] using inside

/-- A bound on the loss of relative normal velocity gives reach across the
interface even when acceleration jumps there. -/
theorem flight_lower {d v : ℝ → ℝ} {T u A : ℝ} (hT : 0 ≤ T)
    (cont : ContinuousOn d (Icc 0 T))
    (speed : ∀ t ∈ Ioo 0 T, HasDerivAt d (v t) t)
    (impulse : ∀ t ∈ Ioo 0 T, u - A * t ≤ v t) :
    d 0 + u * T - A * T ^ 2 / 2 ≤ d T := by
  have mono : MonotoneOn (fun t => d t - u * t + A / 2 * t ^ 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => v t - u + A * t)
      ((cont.sub (continuousOn_const.mul continuousOn_id)).add (by fun_prop)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht ⊢
      have hd := ((speed t ht).sub ((hasDerivAt_id' t).const_mul u)).add
        ((hasDerivAt_pow 2 t).const_mul (A / 2))
      convert hd.hasDerivWithinAt using 1
      ring
    · intro t ht
      rw [interior_Icc] at ht
      linarith only [impulse t ht]
  have h := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp at h
  linarith

/-- Conservative acceleration in m/s² from curvature and the magnetic
Lorentz force for the specified triton speed band. -/
theorem triton_acceleration {q B v m curv : ℝ} (hm : 4.99e-27 ≤ m)
    (hq' : q ≤ 1.603e-19) (hb : 0 ≤ B) (hb' : B ≤ 5.12)
    (hv : 0 ≤ v) (hv' : v ≤ 1.2e6) (hc : curv ≤ 1) :
    curv * v ^ 2 + q * B * v / m ≤ 2.1e14 := by
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg v)
  have v2 : v ^ 2 ≤ (1.2e6 : ℝ) ^ 2 := (sq_le_sq₀ hv (by norm_num)).mpr hv'
  have num := mul_le_mul (mul_le_mul hq' hb' hb (by norm_num)) hv' hv (by norm_num)
  have f : q * B * v / m ≤ 2e14 := by
    apply (div_le_iff₀ (by linarith : 0 < m)).mpr
    linarith only [num, hm]
  linarith only [h1, v2, f]

/-- Relativistic speed in the 15–18 keV triton window, using the ratio of
kinetic energy to rest energy, with speeds in metres per second. -/
theorem triton_speed {x c v : ℝ} (hl : 5.3e-6 ≤ x) (hh : x ≤ 6.5e-6)
    (cl : 2.99e8 ≤ c) (ch : c ≤ 3e8) (hv : 0 ≤ v)
    (rel : v ^ 2 * (1 + x) ^ 2 = x * (2 + x) * c ^ 2) :
    9e5 ≤ v ∧ v ≤ 1.2e6 := by
  have xp : 0 ≤ x := by linarith
  have cp : 0 ≤ c := by linarith
  have lo : 5.3e-6 * 2 * (2.99e8 : ℝ) ^ 2 ≤ x * (2 + x) * c ^ 2 := by
    gcongr
    linarith
  have hi : x * (2 + x) * c ^ 2 ≤ 6.5e-6 * (2 + 6.5e-6) * (3e8 : ℝ) ^ 2 := by gcongr
  constructor
  · by_contra! small
    have cap : v ^ 2 * (1 + x) ^ 2 ≤ (9e5 : ℝ) ^ 2 * (1 + 6.5e-6) ^ 2 := by gcongr
    linarith only [lo, rel, cap]
  · by_contra! big
    have floor : (1.2e6 : ℝ) ^ 2 * 1 ^ 2 ≤ v ^ 2 * (1 + x) ^ 2 := by
      gcongr
      linarith
    linarith only [hi, rel, floor]

/-- The selected birth front crosses the entire permitted liner standoff
before one nanosecond. This tests first incidence and allows later returns. -/
theorem exceeds_liner {initial final : ℝ} (depth : -0.0004 ≤ initial)
    (flight : initial + 6e5 * 1e-9 - 2.1e14 * (1e-9) ^ 2 / 2 ≤ final) :
    0.00004 < final := by linarith

/-- Direct lower bound for the unnormalized Jüttner energy-band mass.
All kinetic energies here are divided by the launch temperature. -/
theorem juttner_band_mass {τ : ℝ} (ht : 0 ≤ τ) :
    1 / 20 ≤ ∫ x in (1 : ℝ)..(6 / 5 : ℝ),
      Real.sqrt x * Real.exp (-x) * (1 + τ * x) * Real.sqrt (1 + τ * x / 2) := by
  have expStep : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5)) := by
    linarith only [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have powStep := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) expStep 6
  have expLower : (1 / 4 : ℝ) ≤ Real.exp (-(6 / 5)) := by
    rw [show -(6 / 5 : ℝ) = (6 : ℕ) * (-(1 / 5 : ℝ)) by norm_num, Real.exp_natCast_mul]
    exact (by norm_num : (1 / 4 : ℝ) ≤ (4 / 5) ^ 6).trans powStep
  have bound := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 6 / 5)
    (f := fun _ : ℝ => (1 / 4 : ℝ))
    (g := fun x : ℝ => Real.sqrt x * Real.exp (-x) * (1 + τ * x) * Real.sqrt (1 + τ * x / 2))
    intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) (by
      intro x hx
      have px : 0 ≤ τ * x := mul_nonneg ht (by linarith [hx.1])
      have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx.1
      have h2 : 1 / 4 ≤ Real.exp (-x) := expLower.trans (Real.exp_le_exp.mpr (by linarith [hx.2]))
      have h3 : 1 ≤ 1 + τ * x := by linarith
      have h4 : 1 ≤ Real.sqrt (1 + τ * x / 2) := Real.one_le_sqrt.mpr (by linarith)
      calc
        (1 / 4 : ℝ) = 1 * (1 / 4) * 1 * 1 := by ring
        _ ≤ _ := by gcongr)
  norm_num at bound ⊢
  exact bound

/-- The normalized mass in a 15–18 keV window is at least one twentieth
when its density is bounded below on [1, 6/5] as in the triton preparation. -/
theorem thermal_window {normalizer mass : ℝ} (hz : 0 < normalizer)
    (cap : normalizer ≤ 1) (band : 1 / 20 ≤ mass) :
    1 / 20 ≤ mass / normalizer := by
  apply (le_div_iff₀ hz).mpr
  linarith

/-- First arrivals and accompanying kinetic energy per square metre of
plasma interface. The geometric Jacobian and solid angle are both included. -/
theorem first_dose {areal dose : ℝ}
    (arrive : 5e19 * 0.0004 * 0.99 * (1 / 20 : ℝ) * (1 / 6 : ℝ) ≤ areal)
    (energy : areal * (15 * 1.602176634e-16) ≤ dose) :
    1.65e14 ≤ areal ∧ 0.39 < dose := by
  constructor <;> linarith only [arrive, energy]

/-- The prompt dose persists if one in a hundred selected trajectories is
discarded. An upper bound on the probability of interruption suffices. -/
theorem attenuated_dose {survive arrivals dose : ℝ} (survival : 0.99 ≤ survive)
    (arrive : 1.65e14 * survive ≤ arrivals)
    (energy : arrivals * (15 * 1.602176634e-16) ≤ dose) : 0.39 < dose := by
  linarith only [survival, arrive, energy]

/-- A bounded Poisson interruption rate during the one-nanosecond flight. -/
theorem uninterrupted {rate : ℝ} (h : rate ≤ 1e7) :
    0.99 ≤ Real.exp (-rate * 1e-9) := by
  linarith only [h, Real.add_one_le_exp (-rate * 1e-9)]

/-- Continuous angular diffusion can be tested with its stopped normal
martingale. The kinetic bracket and the one-sided drift need no axial symmetry. -/
theorem diffusion_flight {rate prob landing : ℝ} (bound : rate ≤ 1000)
    (stopped : prob * (40000 : ℝ) ^ 2 ≤ rate * (1.2e6) ^ 2 * 1e-9)
    (flight : -0.0004 + (6e5 - 40000) * 1e-9 -
      (2.1e14 + rate * 1.2e6) * (1e-9) ^ 2 / 2 ≤ landing) :
    prob < 0.001 ∧ 0.00004 < landing := by
  constructor <;> linarith only [bound, stopped, flight]

/-- The measured dose per unit plasma area and the liner-to-plasma area
ratio force a violation of the native finite-pulse wall-flux limit. -/
theorem not_gross_performance {s : PulseSpec} {h : PulseHistory s.duration} {ratio : ℝ}
    (time : 1e-9 ≤ s.duration) (pos : 0 ≤ ratio) (area : ratio ≤ 2)
    (cap : (s.wallFluxLimit : ℝ) ≤ 1.9e8)
    (integrable : IntervalIntegrable h.wallHeatFlux volume 0 1e-9)
    (dose : 0.39 ≤ ratio * ∫ t in (0 : ℝ)..1e-9, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  intro ok
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1e-9)
    integrable (g := fun _ => (1.9e8 : ℝ)) intervalIntegrable_const (by
      intro t ht
      exact ((ok.maintained.2.wall t ⟨ht.1, ht.2.trans time⟩).2.2).trans cap)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  linarith only [dose, mul_le_mul_of_nonneg_left bound pos, area]

end PlasmaLean.Design.ThermalSheetFirstContact
