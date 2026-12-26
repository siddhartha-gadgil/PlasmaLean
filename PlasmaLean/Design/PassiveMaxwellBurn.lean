/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MaxwellFuelExclusion
import PlasmaLean.Design.FinitePulseVirial
import Mathlib.Tactic

/-! # Closing the first-flight Maxwell energy from the passive fuel inventory

All energies are in keV per initially paid D–T pair. A prefix count bounds
the nuclear input before any force estimate. The ordinary supremum of the
instantaneous electric and excess magnetic energies then controls N-272's
stopped impulse. The complete cycle can be much longer than the first flight. -/

public section
noncomputable section
namespace PlasmaLean.Design.PassiveMaxwellBurn

open Set

/-- A cumulative record on a prefix starting at the prepared cold-circuit, hot-fuel state.
Energy retained in the unchanged guide appears on both sides of the first law. -/
structure FlightPrefix where
  /-- First hits before the first interruption, divided by initial tritium number. -/
  hit : ℝ
  /-- First interruptions before material contact, in the same units. -/
  interrupted : ℝ
  /-- Permanently unavailable nuclei from that first-hitting population. -/
  retained : ℝ
  /-- Primary D–T events per initial pair. -/
  burn : ℝ
  /-- Decays of original tritons per initial pair. -/
  tritiumDecay : ℝ
  /-- Actual magnetic energy. -/
  magnetic : ℝ
  /-- Magnetic energy of the initial harmonic guide at the conserved flux. -/
  guide : ℝ
  /-- Magnetic energy of the difference field at that same flux. -/
  excess : ℝ
  /-- Electric energy, initially zero. -/
  electric : ℝ
  /-- Remaining nonnegative stored or escaped nonrest energy in the first-law upper bound. -/
  other : ℝ
  /-- Additional nonnuclear energy supplied on this prefix beyond the paid hot stock. -/
  extra : ℝ
  /-- An initial nucleus encounters a first hit at most once. -/
  hit_le : hit ≤ 1
  /-- Material response on each actual first-hit cohort. -/
  capture : 0.995 * hit ≤ retained
  /-- Each early primary either interrupts virgin flight or uses a returned first arrival. -/
  early : burn ≤ interrupted + (hit - retained)
  /-- An original triton can fuse or decay at most once. -/
  disjoint : burn + tritiumDecay ≤ 1
  /-- Fixed-flux Hodge orthogonality. -/
  hodge : magnetic = guide + excess
  /-- The remaining accounted energy cannot finance the pulse by becoming negative. -/
  other_nonneg : 0 ≤ other
  /-- Full-product first law, already granting every primary neutron's eventual beta energy. -/
  balance : magnetic + electric + other ≤ guide + 94 + 18373 * burn + 18.7 * tritiumDecay + extra

/-- Stop the nuclear source with the unperturbed-flight/first-hit counting argument. -/
theorem prefix_burn (p : FlightPrefix) : p.burn ≤ 0.005 + p.interrupted := by
  linarith only [p.early, p.hit_le, p.capture]

/-- Exclude mutually incompatible primary and original-tritium beta credits. -/
theorem disjoint_field (p : FlightPrefix) :
    p.electric + p.excess ≤ 112.7 + 18354.3 * (0.005 + p.interrupted) + p.extra := by
  linarith only [p.hodge, p.balance, p.other_nonneg, p.disjoint, prefix_burn p]

/-- A measured early beta count can bound its contribution directly. -/
theorem timed_field (p : FlightPrefix) : p.electric + p.excess ≤
    94 + 18373 * (0.005 + p.interrupted) + 18.7 * p.tritiumDecay + p.extra := by
  linarith only [p.hodge, p.balance, p.other_nonneg, prefix_burn p]

/-- Supremum of actual field energies in the physical vessel over the first-flight interval. -/
@[expose] def exposure (P : ℝ → FlightPrefix) (T : ℝ) : ℝ :=
  sSup ((fun t => (P t).electric + (P t).excess) '' Icc 0 T)

/-- A uniform bound on all prefixes bounds the physical supremum, with no continuity premise. -/
theorem prefix_sup {P : ℝ → FlightPrefix} {T limit : ℝ} (hT : 0 ≤ T)
    (bounds : ∀ t ∈ Icc 0 T, (P t).electric + (P t).excess ≤ limit) : exposure P T ≤ limit := by
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact bounds t ht

/-- Field inventory needs no independently supplied cap. An extra reservoir is counted
on every prefix where its energy is available, even if restored before the end. -/
theorem passive_sup {P : ℝ → FlightPrefix} {T dose supply : ℝ} (hT : 0 ≤ T)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ dose ∧ (P t).extra ≤ supply) :
    exposure P T ≤ 112.7 + 18354.3 * (0.005 + dose) + supply := by
  apply prefix_sup hT
  intro t ht
  obtain ⟨hd, he⟩ := budget t ht
  linarith only [disjoint_field (P t), hd, he]

/-- At all early times up to 92.5 fs the full electric and excess magnetic energy
is below 207 keV per pair even if all original tritium decay energy is available. -/
theorem passive_207 {P : ℝ → FlightPrefix} {T : ℝ} (hT : 0 ≤ T)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ 0.0000925 ∧ (P t).extra ≤ 0) :
    exposure P T < 207 := by linarith only [passive_sup hT budget]

/-- Optional measured decay rate, needed only on the first-flight interval. -/
theorem decay_clock {rate T decayed : ℝ} (hr : rate ≤ 1e-8) (ht : T ≤ 92.5e-15)
    (hT : 0 ≤ T) (law : decayed ≤ rate * T) : decayed ≤ 1e-21 := by
  linarith only [law, mul_le_mul_of_nonneg_right hr hT, ht]

/-- First-flight storage using the independently measured prefix decay count. -/
theorem timed_sup {P : ℝ → FlightPrefix} {T : ℝ} (hT : 0 ≤ T)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ 0.0000666 ∧
      (P t).tritiumDecay ≤ 1e-21 ∧ (P t).extra ≤ 0) : exposure P T ≤ 187.1 := by
  apply prefix_sup hT
  intro t ht
  obtain ⟨hi, hd, he⟩ := budget t ht
  linarith only [timed_field (P t), hi, hd, he]

/-- Price missed flight from the derived inventory. An early horizon can use the
first-hit count directly without assuming a continuation of the kinetic evolution. -/
theorem stock_at_horizon {b hit interrupts charge cap : ℝ} (hc : charge ≤ cap)
    (flight : b ≤ 0.0050925 ∨ (0.0124 * (0.996768 - hit - interrupts) ≤ 2.038e-7 * charge ∧
      b + 0.995 * hit ≤ 1)) (hi : interrupts ≤ 0.00006475) (hcap : cap ≤ 629.834) :
    b < 0.01858014 := by
  rcases flight with early | ⟨miss, stock⟩
  · linarith only [early]
  · linarith only [miss, stock, hc, hi, hcap]

/-- At 0.2 nm the passive start, even without a first-flight beta clock, enforces
substantial permanent loss and a small all-horizon event count. -/
theorem compact_stock {P : ℝ → FlightPrefix} {T x hit interrupts b : ℝ}
    (hT : 0 ≤ T) (hx : x ∈ Icc (0 : ℝ) 1)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ 0.000037 ∧ (P t).extra ≤ 0)
    (hi : interrupts ≤ 0.000037)
    (miss : 0.0124 * (0.996768 - hit - interrupts) ≤ 2.038e-7 * (exposure P T * x ^ 2))
    (stock : b + 0.995 * hit ≤ 1) : 0.99335 < hit ∧ b < 0.011608 := by
  have scale := pow_le_pow_left₀ hx.1 hx.2 2
  have h := mul_le_mul_of_nonneg_right (passive_sup hT budget) (sq_nonneg x)
  have h' : exposure P T * x ^ 2 ≤ 205.151 := by linarith only [h, scale]
  constructor <;> linarith only [miss, stock, hi, h']

/-- For ℓ≤0.35 nm the same-history registered positive net-electric predicate fails,
even granting every primary neutron and every unused original triton full beta heat. -/
theorem no_passive_net_goal {P : ℝ → FlightPrefix} {T x hit interrupts b decay : ℝ}
    {U heat efficiency draw unitNet scale net target : ℝ}
    (hT : 0 ≤ T) (hx : x ∈ Icc (0 : ℝ) 1.75)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ 0.00006475 ∧ (P t).extra ≤ 0)
    (hi : interrupts ≤ 0.00006475)
    (flight : b ≤ 0.0050925 ∨
      (0.0124 * (0.996768 - hit - interrupts) ≤ 2.038e-7 * (exposure P T * x ^ 2) ∧
        b + 0.995 * hit ≤ 1)) (disjoint : b + decay ≤ 1) (hot : 90 ≤ U)
    (energy : heat ≤ U + 18373 * b + 18.7 * decay) (hh : 0 ≤ heat)
    (hη : efficiency ≤ 0.4) (paid : 2 * U ≤ draw) (cycle : unitNet ≤ efficiency * heat - draw)
    (hs : 0 < scale) (units : net = scale * unitNet) (ht : 0 < target)
    (maintained : Prop) (fusion start sustain : ℝ) : unitNet < -0.109 ∧
    ¬ (Contract.PulseGoal.netElectric target ht).Met maintained fusion start sustain net := by
  have xs := pow_le_pow_left₀ hx.1 hx.2 2
  have mul := mul_le_mul_of_nonneg_right (passive_sup hT budget) (sq_nonneg x)
  have hcap : exposure P T * x ^ 2 ≤ 629.834 := by linarith only [mul, xs]
  have hb := stock_at_horizon hcap flight hi le_rfl
  have hn : unitNet < -0.109 := by
    linarith only [hb, disjoint, hot, energy, mul_le_mul_of_nonneg_right hη hh, paid, cycle]
  refine ⟨hn, ?_⟩
  intro met
  have neg := mul_neg_of_pos_of_neg hs (show unitNet < 0 by linarith only [hn])
  exact (not_lt_of_ge (ht.trans_le met.2).le) (units ▸ neg)

/-- A first-flight beta-rate ceiling raises the minor-length range to 0.36 nm.
The subsequent full cycle may still count all original tritium beta energy. -/
theorem clocked_stock {P : ℝ → FlightPrefix} {T x hit interrupts b : ℝ}
    (hT : 0 ≤ T) (hx : x ∈ Icc (0 : ℝ) 1.8)
    (budget : ∀ t ∈ Icc 0 T, (P t).interrupted ≤ 0.0000666 ∧
      (P t).tritiumDecay ≤ 1e-21 ∧ (P t).extra ≤ 0) (hi : interrupts ≤ 0.0000666)
    (flight : b ≤ 0.0050925 ∨
      (0.0124 * (0.996768 - hit - interrupts) ≤ 2.038e-7 * (exposure P T * x ^ 2) ∧
        b + 0.995 * hit ≤ 1)) : b < 0.018196 := by
  have xs := pow_le_pow_left₀ hx.1 hx.2 2
  have mul := mul_le_mul_of_nonneg_right (timed_sup hT budget) (sq_nonneg x)
  have hcap : exposure P T * x ^ 2 ≤ 187.1 * 1.8 ^ 2 := by linarith only [mul, xs]
  rcases flight with early | ⟨miss, stock⟩
  · linarith only [early]
  · linarith only [miss, stock, hcap, hi]

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Across paired faces of a meridian cut, a harmonic potential jumps by one constant period.
The boundary integral left by Green's formula is exactly that period times the cut flux of
the perturbation field. Equal flux therefore gives the orthogonality for the energy ledger. -/
theorem cut_pairing_eq_period_flux {Face : Type*} [MeasurableSpace Face] (area : Measure Face)
    (upper lower normal : Face → ℝ) {period : ℝ} (hi : Integrable normal area)
    (jump : ∀ᵐ x ∂area, upper x - lower x = period) :
    Integrable (fun x => upper x * normal x - lower x * normal x) area ∧
      (∫ x, upper x * normal x - lower x * normal x ∂area) = period * ∫ x, normal x ∂area := by
  have trace : (fun x => upper x * normal x - lower x * normal x) =ᵐ[area]
      (fun x => period * normal x) := by
    filter_upwards [jump] with x hx
    rw [← sub_mul, hx]
  exact ⟨(hi.const_mul period).congr trace.symm,
    (integral_congr_ae trace).trans (integral_const_mul ..)⟩

/-- Green's identity on a cut vessel, a constant potential jump, and matched flux yield the
magnetic-energy excess used by the passive first law. The inner product is the volume pairing. -/
theorem magnetic_excess_from_cut {Face V : Type*} [MeasurableSpace Face]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (area : Measure Face) (B H : V) (μ : ℝ)
    (upper lower normal : Face → ℝ) {period : ℝ} (hi : Integrable normal area)
    (green : ⟪B - H, H⟫ = ∫ x, upper x * normal x - lower x * normal x ∂area)
    (jump : ∀ᵐ x ∂area, upper x - lower x = period) (flux : ∫ x, normal x ∂area = 0) :
    (‖B‖ ^ 2 - ‖H‖ ^ 2) / (2 * μ) = ‖B - H‖ ^ 2 / (2 * μ) := by
  apply FinitePulseVirial.magnetic_trace_excess
  rw [green, (cut_pairing_eq_period_flux area upper lower normal hi jump).2, flux, mul_zero]

/-- Count distinct original fuel nuclei by their first interruption or arrival. The early
bound charges each nonretained arrival at most once. Any burn time obeys the complement bound
when a permanently retained nucleus cannot fuse later. Independence is unnecessary. -/
theorem first_arrival_inventory {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hit interrupted retained earlyBurn everBurn : Set Ω)
    {capture : ℝ} (hret : retained ⊆ hit) (hm : MeasurableSet retained)
    (fraction : capture * μ.real hit ≤ μ.real retained)
    (early : earlyBurn ⊆ interrupted ∪ (hit \ retained)) (closed : everBurn ⊆ retainedᶜ) :
    μ.real earlyBurn ≤ μ.real interrupted + (1 - capture) * μ.real hit ∧
      μ.real everBurn + capture * μ.real hit ≤ 1 := by
  have h := (measureReal_mono (μ := μ) early).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff hret hm] at h
  have hfinal := measureReal_mono (μ := μ) closed
  rw [probReal_compl_eq_one_sub hm] at hfinal
  constructor <;> linarith only [h, hfinal, fraction]

/-- Upper bound on the final burn for any stopping time from one prefix stock estimate. `base`
contains initial energy and all separately credited sources per original pair. `slope` converts
that energy into missed-fuel fraction at the chosen size, and `release` is energy per event. -/
theorem burn_bound_of_capture {burn capture cohort interrupt slope base release early field hit : ℝ}
    (hα : 0 ≤ capture) (hk : 0 ≤ slope) (hQ : 0 ≤ release)
    (hprefix : early ≤ 1 - capture + interrupt) (hfield : field ≤ base + release * early)
    (history : burn ≤ early ∨
      (cohort - interrupt - slope * field ≤ hit ∧ burn + capture * hit ≤ 1)) :
    burn ≤ max (1 - capture + interrupt) (1 - capture *
      (cohort - interrupt - slope * (base + release * (1 - capture + interrupt)))) := by
  rcases history with h | ⟨hcontact, hstock⟩
  · exact (h.trans hprefix).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have energy := hfield.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprefix hQ))
  have contact := (sub_le_sub_left (mul_le_mul_of_nonneg_left energy hk) _).trans hcontact
  linarith only [hstock, mul_le_mul_of_nonneg_left contact hα]

/-- At 0.2 nm the all-product passive ledger still excludes positive electricity with 99%
permanent first-hit capture. The electric surplus is expressed in keV per original pair. -/
theorem one_percent_return {burn early field hit net : ℝ}
    (hprefix : early ≤ 1 - 0.99 + 0.000037) (hfield : field ≤ 94 + 18.7 + 18400 * early)
    (history : burn ≤ early ∨
      (0.0124 * (0.996768 - hit - 0.000037) ≤ 2.038e-7 * field ∧ burn + 0.99 * hit ≤ 1))
    (cycle : net ≤ 7360 * burn - 144 + 7.48) : burn < 0.01809 ∧ net < -3.4 := by
  have mass := burn_bound_of_capture (capture := 0.99) (cohort := 0.996768)
    (slope := 2.038e-7 / 0.0124) (hit := hit) (burn := burn)
    (by norm_num) (by norm_num) (by norm_num) hprefix hfield (by
      rcases history with shorter | ⟨price, stock⟩
      · exact Or.inl shorter
      · exact Or.inr ⟨by linarith only [price], stock⟩)
  norm_num at mass
  constructor <;> linarith only [mass, cycle]

end PlasmaLean.Design.PassiveMaxwellBurn
