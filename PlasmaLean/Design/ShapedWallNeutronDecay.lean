/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PlasmaLean.Theory.Contract.PulseGain
public import Mathlib.Tactic

/-!
# Finite-lifetime flight to a remote neutron collector

Lengths divided by the speed of light are in seconds. Momentum times the
speed of light and rest energy are in MeV. The lifetime and two-body spectrum
are empirical inputs. Survival fractions refer to exponential transport.
-/

public section
namespace PlasmaLean.Design.ShapedWallNeutronDecay

/-- The momentum of a boosted neutron under the narrow-fuel kinematic bounds. -/
theorem lab_momentum_cap {p q beta energy gamma : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ beta)
    (he : 0 ≤ energy) (hu : q ≤ 164) (hβ : beta ≤ 713 / 100000)
    (hE : energy ≤ 955) (hγ : gamma ≤ 100003 / 100000)
    (hboost : p ≤ gamma * (q + beta * energy)) : p < 171 := by
  calc
    p ≤ gamma * (q + beta * energy) := hboost
    _ ≤ (100003 / 100000) * (q + beta * energy) :=
      mul_le_mul_of_nonneg_right hγ (by positivity)
    _ ≤ (100003 / 100000) * (164 + (713 / 100000) * 955) := by gcongr
    _ < 171 := by norm_num

/-- Momentum and mass bounds give a decay length below 165 light-seconds at 900 s. -/
theorem decay_length_cap {p mass tau : ℝ} (hp : p ≤ 171)
    (hm : 939 ≤ mass) (ht : 0 ≤ tau) (hτ : tau ≤ 900) :
    p / mass * tau < 165 := by
  calc
    p / mass * tau ≤ (171 / 939) * tau := by
      apply mul_le_mul_of_nonneg_right _ ht
      apply (div_le_iff₀ (show 0 < mass by linarith)).2
      linarith
    _ ≤ (171 / 939) * 900 := by gcongr
    _ < 165 := by norm_num

/-- Kinetic energy cap from the on-shell identity K(E + mc²) = (pc)². -/
theorem kinetic_energy_cap {p mass energy kin : ℝ}
    (hp : 0 ≤ p) (hpu : p ≤ 171) (hm : 939 ≤ mass) (hE : mass ≤ energy)
    (hkin : kin = p ^ 2 / (energy + mass)) : kin < 78 / 5 := by
  rw [hkin, div_lt_iff₀ (show 0 < energy + mass by linarith)]
  have hsq : p ^ 2 ≤ (171 : ℝ) ^ 2 := by gcongr
  linarith

/-- Deep and exterior segments add at the first crossing of the template interface. -/
theorem deep_flight {flight inside clearance w radius horizon : ℝ}
    (hw : 0 ≤ w) (hi : w + horizon < inside) (hr : 2 * horizon < radius)
    (hc : 2 * w + 2 * radius < clearance) (hf : inside + clearance ≤ flight) :
    5 * horizon < flight := by linarith

/-- An upper bound on the normalized reaction rate gives a minimum duration
to reach a positive burn fraction. This uses the entire preceding interval. -/
theorem burn_clock {b : ℝ → ℝ} {T rate : ℝ} (hT : 0 < T)
    (hi : b 0 = 0) (hc : ContinuousOn b (Set.Icc 0 T))
    (hd : DifferentiableOn ℝ b (Set.Ioo 0 T))
    (hr : ∀ t ∈ Set.Ioo 0 T, deriv b t ≤ rate) : b T ≤ rate * T := by
  obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope b hT hc hd
  have h := hr s hs
  rw [heq, hi, sub_zero, sub_zero] at h
  exact (div_le_iff₀ hT).mp h

/-- For bimolecular depletion, the derivative of the reciprocal surviving
fraction is bounded above by the density times the kernel ceiling. -/
theorem reciprocal_burn_clock {f : ℝ → ℝ} {T rate : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Set.Icc 0 T)) (hi : f 0 = 1)
    (hp : ∀ t ∈ Set.Icc 0 T, 0 < f t)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∃ z, HasDerivAt f z t ∧ -(rate * f t ^ 2) ≤ z) :
    (f T)⁻¹ - 1 ≤ rate * T := by
  have hrec (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      ∃ z, HasDerivAt (fun s => (f s)⁻¹ - 1) z t ∧ z ≤ rate := by
    obtain ⟨v, hv, hvbound⟩ := hd t ht
    have hpos := hp t ⟨ht.1.le, ht.2.le⟩
    refine ⟨_, (hv.inv hpos.ne').sub_const 1, ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
    linarith only [hvbound]
  apply burn_clock (b := fun t => (f t)⁻¹ - 1) hT (by simp [hi])
    ((hc.inv₀ fun t ht => (hp t ht).ne').sub continuousOn_const)
    (fun t ht => (hrec t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hrec t ht).choose_spec.1.deriv]
  exact (hrec t ht).choose_spec.2

/-- The evaluated ceiling for the selected narrow shells at nominal density
requires more than 9.12 seconds to burn 3 percent. -/
theorem narrow_clock_seconds {T : ℝ}
    (h : (0.97 : ℝ)⁻¹ - 1 ≤ (5e19 * 6.780e-23) * T) : 9.12 < T := by
  linarith only [h]

/-- Even the wider speed box and a five-percent upward change in the
cross-section ceiling leave more than 8.07 seconds to first passage. -/
theorem wider_clock_seconds {T : ℝ}
    (h : (0.97 : ℝ)⁻¹ - 1 ≤ (5e19 * 1.05 * 7.292e-23) * T) : 8.07 < T := by
  linarith only [h]

/-- A collector at the proof's minimum five-horizon flight fails the
11.4 MeV expected credit even when sized to the actual stopping time.
The upper energy and decay length refer to the wider narrow-fuel box. -/
theorem stopping_time_credit_fails {flight length horizon energy : ℝ}
    (ht : 8.07 ≤ horizon) (hf : 5 * horizon ≤ flight)
    (hl : 0 < length) (hu : length ≤ 160) (hE : energy ≤ 14.65) :
    energy * Real.exp (-(flight / length)) < 11.4 := by
  have hr : 807 / 3200 ≤ flight / length := by
    apply (le_div_iff₀ hl).2
    linarith only [ht, hf, hu]
  have hb : (1 + 807 / 102400 : ℝ) ≤ Real.exp (807 / 102400) := by
    linarith only [Real.add_one_le_exp (807 / 102400)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 807 / 102400) hb 32
  have hexp : Real.exp (807 / 3200) = Real.exp (807 / 102400) ^ 32 := by
    convert Real.exp_natCast_mul 32 (807 / 102400 : ℝ) using 1
    norm_num
  have hratio : (14.65 / 11.4 : ℝ) < Real.exp (flight / length) := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr hr)
    rw [hexp]
    exact lt_of_lt_of_le (by norm_num) hp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [hratio, hE]

/-- An exact exponential estimate, using exp(1/33) ≥ 34/33 sixteen times. -/
theorem survival_at_eighty {flight length : ℝ} (hf : 80 ≤ flight)
    (hl : 0 < length) (hu : length ≤ 165) :
    Real.exp (-(flight / length)) < 5 / 8 := by
  have hr : 16 / 33 ≤ flight / length := by
    apply (le_div_iff₀ hl).2
    linarith
  have hb : (34 / 33 : ℝ) ≤ Real.exp (1 / 33) := by
    linarith only [Real.add_one_le_exp (1 / 33)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 34 / 33) hb 16
  have hmul : Real.exp (16 / 33) = Real.exp (1 / 33) ^ 16 := by
    simpa only [Nat.cast_ofNat, ← div_eq_mul_inv, one_div] using
      Real.exp_natCast_mul 16 (1 / 33)
  have he : (8 / 5 : ℝ) < Real.exp (16 / 33) := by
    rw [hmul]
    exact lt_of_lt_of_le (by norm_num) hp
  have hpos := Real.exp_pos (flight / length)
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ hpos]
  linarith only [he, Real.exp_le_exp.mpr hr]

/-- Even perfect collection of all surviving neutron kinetic energy misses
the 95% credit based on 12 MeV per deep birth. -/
theorem deep_credit_fails {fraction energy : ℝ} (hf : fraction ≤ 5 / 8)
    (he : 0 ≤ energy) (hu : energy ≤ 78 / 5) :
    fraction * energy ≤ 39 / 4 ∧ fraction * energy < 95 / 100 * 12 := by
  have h : fraction * energy ≤ 39 / 4 := calc
    _ ≤ (5 / 8) * energy := mul_le_mul_of_nonneg_right hf he
    _ ≤ (5 / 8) * (78 / 5) := by gcongr
    _ = _ := by norm_num
  exact ⟨h, by linarith⟩

/-- The startup comparison grants all neutron kinetic energy from edge births.
Counts and energies are per initially loaded pair, with MeV for each birth. -/
theorem net_excluded {edge usable efficiency startup : ℝ}
    (hEdge : edge ≤ 1 / 2500) (hu : usable ≤ (3 / 100) * (39 / 4) + edge * (78 / 5))
    (hU : 0 ≤ usable) (hη : efficiency ≤ 1 / 5) (hs : 60 ≤ startup) :
    1000 * (efficiency * usable) < startup := by
  have hprod := mul_le_mul_of_nonneg_right hη hU
  linarith

/-- Reject the same positive electrical goal used for the undecayed pulse.
The account compares heater-adjusted income and startup in keV per loaded
pair. The positive factor converts joules of net electric output into
that common unit and includes the heater efficiency. -/
theorem rejects_electric_goal {edge usable efficiency startup scale net target : ℝ}
    (hEdge : edge ≤ 1 / 2500) (hu : usable ≤ (3 / 100) * (39 / 4) + edge * (78 / 5))
    (hU : 0 ≤ usable) (hη : efficiency ≤ 1 / 5) (hs : 60 ≤ startup)
    (hc : 0 < scale) (haccount : scale * net ≤ 1000 * (efficiency * usable) - startup)
    (hg : 0 < target) (maintained : Prop) (fusion start sustain : ℝ) :
    ¬ (Contract.PulseGoal.netElectric target hg).Met maintained fusion start sustain net := by
  intro achieved
  have hnet : target ≤ net := achieved.2
  have hpositive := mul_pos hc (hg.trans_le hnet)
  linarith only [net_excluded hEdge hu hU hη hs, haccount, hpositive]

/-- At arbitrarily increasing minimum clearance, any fixed per-loaded-pair
undecayed energy ceiling eventually gives less return than positive startup. -/
theorem eventually_below_startup {clearance : ℝ → ℝ} {energyCap startup : ℝ}
    (hd : Filter.Tendsto clearance Filter.atTop Filter.atTop) (hs : 0 < startup) :
    ∀ᶠ D in Filter.atTop, energyCap * Real.exp (-(clearance D / 165)) < startup := by
  have hdiv := hd.atTop_div_const (by norm_num : (0 : ℝ) < 165)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul energyCap
  simpa [Function.comp_def] using h.eventually (gt_mem_nhds (by simpa using hs))

end PlasmaLean.Design.ShapedWallNeutronDecay
