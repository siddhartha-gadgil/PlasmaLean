/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # Energy collected at the local shaped wall

These results use the birth-energy-weighted law of first flight lengths.
Lengths, uniform loss coefficients, deadlines, and non-core event counts
are independent inputs. N-276 proves the geometric mean-length bound and
derives the stopped random-flight balance for conservative thermalization.
-/

public section
open MeasureTheory
namespace PlasmaLean.Design.LocalEnergyEscape

/-- Ballistic survival with a uniform first-loss coefficient and a finite
path-length cutoff for readout. The resulting fraction is dimensionless. -/
noncomputable def timedSurvival (κ cutoff length : ℝ) : ℝ :=
  if length ≤ cutoff then Real.exp (-(κ * length)) else 0

/-- A first moment controls both the removal probability on a path and
the share of the emission that arrives too late. -/
theorem timed_point {κ cutoff length : ℝ} (hk : 0 ≤ κ) (hL : 0 < cutoff) (hl : 0 ≤ length) :
    1 - (κ + cutoff⁻¹) * length ≤ timedSurvival κ cutoff length := by
  by_cases h : length ≤ cutoff
  · simp only [timedSurvival, h, ↓reduceIte]
    linarith only [Real.add_one_le_exp (-(κ * length)),
      mul_nonneg (inv_nonneg.mpr hL.le) hl]
  · simp only [timedSurvival, h, ↓reduceIte]
    have hone : 1 ≤ cutoff⁻¹ * length := by
      rw [← div_eq_inv_mul]
      exact (one_le_div hL).mpr (le_of_not_ge h)
    linarith only [hone, mul_nonneg hk hl]

/-- A normalized energy-weighted length law and any integrable lower
response give a true mean collected-energy bound. -/
theorem timed_average {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (length response : X → ℝ) (hi : Integrable length μ) (hr : Integrable response μ)
    {κ cutoff : ℝ} (hk : 0 ≤ κ) (hL : 0 < cutoff) (hl : ∀ x, 0 ≤ length x)
    (hc : ∀ x, timedSurvival κ cutoff (length x) ≤ response x) :
    1 - (κ + cutoff⁻¹) * (∫ x, length x ∂μ) ≤ ∫ x, response x ∂μ := by
  have h := integral_mono ((integrable_const (1 : ℝ)).sub (hi.const_mul (κ + cutoff⁻¹))) hr
    (fun x => (timed_point hk hL (hl x)).trans (hc x))
  simpa only [Pi.sub_apply, Pi.one_apply, integral_sub (integrable_const (1 : ℝ))
    (hi.const_mul (κ + cutoff⁻¹)), integral_const_mul, integral_const, probReal_univ,
    one_smul] using h

/-- A 100 km minor-radius enclosure, with specified opacity and local
wall capture, gives usable finite net output when all other draw is paid. -/
theorem local_gate {meanLength transmission gross startup draw net : ℝ}
    (hl : meanLength ≤ 1.58 * 1e5)
    (ht : 1 - (1e-7 + (4e7 : ℝ)⁻¹) * meanLength ≤ transmission)
    (hg : 0.4 * 0.9 * 0.04 * 13470 * transmission ≤ gross)
    (hu : startup ≤ 94) (hd : draw ≤ 1) (hn : gross - 2 * startup - draw ≤ net) :
    0.9802 < transmission ∧ 1.13 < net := by constructor <;> linarith

/-- The original accepted reactions imply both a bound on the conditional
mean newborn neutron energy in MeV and a bound on the flight length in
light-seconds, using lab momentum to transform the rest lifetime. -/
theorem neutron_caps {meanK p length : ℝ}
    (hk : meanK ≤ 17.590 + 0.090 - 3.42 + 0.00012 * 960)
    (hp : p ≤ 1.00012 * 165 + 0.01502 * 960)
    (hl : length * 939 ≤ p * 900) : meanK < 14.38 ∧ length < 172.1 := by
  constructor <;> linarith

/-- Concatenate the causal path of the initially loaded triton with an
arbitrary causal energy carrier after its primary reaction. The collector
can be any point of the material wall. -/
theorem causal_tag_clearance {X : Type*} [PseudoMetricSpace X] (initial birth wall : X)
    {gap c v t readout : ℝ} (hgap : gap ≤ dist initial wall)
    (hT : dist initial birth ≤ c * t) (hcarrier : dist birth wall ≤ v * (readout - t)) :
    gap ≤ c * t + v * (readout - t) :=
  hgap.trans ((dist_triangle initial birth wall).trans (add_le_add hT hcarrier))

/-- For all N-275 original tritons and every energy carrier, the initial
support gap precludes wall delivery by the 6.2 s gate. For a newborn
uncollided neutron from that gate the later lower bound uses its speed. -/
theorem local_readout {minor t readout : ℝ} (hm : 4e10 ≤ minor) (ht : t ≤ 6.2) :
    (0.24966 * minor ≤ 3e8 * t + 3e8 * (readout - t) → 33.28 ≤ readout) ∧
    (0.24966 * minor ≤ 3e8 * t + (0.192 * 3e8) * (readout - t) → 147.28 ≤ readout) := by
  constructor <;> intro h <;> linarith only [hm, ht, h]

/-- The N-275 minimum distance, in metres, bounds the whole ballistic
intact-neutron transmission at all collection times. -/
theorem core_transmission {minor gap length : ℝ} (hminor : 4e10 ≤ minor)
    (hg : 0.349 * minor ≤ gap) (hl : 0 < length) (hcap : length ≤ 172.1 * 3e8) :
    Real.exp (-(gap / length)) < 0.765 := by
  have hq : 0.27 ≤ gap / length := (le_div_iff₀ hl).mpr (by linarith)
  have hpoly := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.27 : ℝ)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hpoly
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith only [hpoly, Real.exp_le_exp.mpr hq]

/-- Other births and independently collected electricity stay visible in
the large-radius ledger. Units are keV per paid hot pair. -/
theorem core_gate {edge other net : ℝ}
    (h : net ≤ 0.4 * (0.04 * 14380 * 0.765 + 18000 * edge) + other - 180) :
    net ≤ -3.9888 + 7200 * edge + other := by linarith

/-- The true hot radius, protected core, and the causal reach of all other
original tritons give a separate per-reference-volume gate comparison. -/
theorem plateau_and_transition {annular net : ℝ} (he : annular ≤ 0.0028)
    (h : net ≤ 0.4 * 14380 * (0.04 * 0.65 ^ 2 * 0.765 + annular * 0.858) -
      180 * 0.70 ^ 2) : net < 0 := by linarith

/-- No collection model can overcome a mandatory waiting electricity debit
larger than all the available nuclear and recoverable startup energy. The
two cases count all original T, or only events through the protected gate. -/
theorem waiting_debit {b U debit net : ℝ} (hu : 90 * 0.70 ^ 2 ≤ U)
    (hnet : net ≤ 0.4 * (18400 * b + U) - 2 * U - debit) :
    (b ≤ 0.75 ^ 2 → net ≤ 4069.44 - debit) ∧
    (b + 0.96 * 0.65 ^ 2 ≤ 0.75 ^ 2 → net ≤ 1084.224 - debit) := by
  constructor <;> intro h <;> linarith

/-- Original tritons may also beta decay in the campaign. Counting each
decay or fusion only once leaves the total-stock ceiling unchanged and
raises the gate ceiling by less than 3.034 keV per reference pair. -/
theorem waiting_debit_with_tritium {b decays U debit net : ℝ}
    (hd : 0 ≤ decays) (hstock : b + decays ≤ 0.75 ^ 2) (hu : 90 * 0.70 ^ 2 ≤ U)
    (hnet : net ≤ 0.4 * (18400 * b + 18.7 * decays + U) - 2 * U - debit) :
    net ≤ 4069.44 - debit ∧
      (b + 0.96 * 0.65 ^ 2 ≤ 0.75 ^ 2 → net ≤ 1087.258 - debit) := by
  constructor
  · linarith
  · intro h
    linarith

/-- A permanently metered electrical draw while waiting grows linearly
with the minor radius in the per-reference-pair ledger. -/
theorem wait_cost {p minor readout debit : ℝ} (hp : 0 ≤ p)
    (hgap : 0.24966 * minor ≤ 3e8 * readout) (hmeter : p * readout ≤ debit) :
    p * (0.24966 * minor / 3e8) ≤ debit :=
  (mul_le_mul_of_nonneg_left (by linarith only [hgap]) hp).trans hmeter

/-- On a sufficiently large tube the suppression applies with arbitrary
burn up to the full closed hot inventory, even returning its startup heat. -/
theorem any_burn_core {minor gap length : ℝ} (hm : 6e11 ≤ minor)
    (hg : 0.349 * minor ≤ gap) (hl : 0 < length) (hu : length ≤ 172.1 * 3e8) :
    Real.exp (-(gap / length)) < 0.02 := by
  have hq : 4 ≤ gap / length := (le_div_iff₀ hl).mpr (by linarith)
  have hpoly := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at hpoly
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith only [hpoly, Real.exp_le_exp.mpr hq]

/-- Complete return of the hot startup stock still leaves a deficit
when at most 0.4 percent as many extra unprotected events are credited. -/
theorem any_burn_budget {b edge U net : ℝ} (hb : b ≤ 1) (he : edge ≤ 0.004)
    (hu : 90 ≤ U) (hn : net ≤ 0.4 * (U + 14380 * 0.02 * b + 18000 * edge) - 2 * U) :
    net < 0 := by linarith

/-- Energy crossing a gap by the neutron and its direct descendants
requires either a sufficiently long parent track or a sufficiently long
descendant track. A first absolute moment of the latter is enough. -/
theorem two_stage_range {parent descendant reached suffix h : ℝ}
    (hpos : 0 < h) (hparent : parent ≤ 0.012)
    (hmoment : h * descendant ≤ suffix) (hsmall : suffix ≤ 0.01 * h)
    (hunion : reached ≤ parent + descendant) : reached ≤ 0.022 := by
  have hd : descendant ≤ 0.01 := (mul_le_mul_iff_right₀ hpos).mp
    (hmoment.trans (hsmall.trans_eq (mul_comm _ _)))
  linarith

/-- Even granting the full initial thermal inventory, any number of
primary reactions up to the entire stock fails under the two-stage range
and the indicated small unprotected event allowance. -/
theorem descendant_budget {b edge U net : ℝ} (hb : b ≤ 1) (he : edge ≤ 0.001)
    (hu : 90 ≤ U) (hn : net ≤ 0.4 * (U + 15170 * 0.022 * b + 18800 * edge) - 2 * U) :
    net < 0 := by linarith

/-- The polynomial corrector for an isotropic, conservative, constant-speed
Poisson random flight has constant positive generator on the whole slab.
Here w denotes the current vertical velocity. -/
theorem flight_generator (z w : ℝ) {v ν : ℝ} (hν : 0 < ν) :
    w * (2 * z + 2 * w / ν) + ν * ((z ^ 2 + 2 * (v ^ 2 / 3) / ν ^ 2) -
      (z ^ 2 + 2 * z * w / ν + 2 * w ^ 2 / ν ^ 2)) = 2 * v ^ 2 / (3 * ν) := by
  field_simp [hν.ne']
  ring

/-- The stopped Dynkin balance for this corrector gives a time bound in
terms of the physical minor radius only. It applies to each truncation
of the material exit time, and hence to its expectation by monotone convergence. -/
theorem stopped_flight {a v ν time base terminal : ℝ} (hv : 0 < v) (hν : 0 < ν)
    (hbase : 0 ≤ base) (hterm : terminal ≤ a ^ 2 + 2 * a * v / ν + 2 * v ^ 2 / ν ^ 2)
    (hbal : terminal = base + 2 * v ^ 2 / (3 * ν) * time) :
    time ≤ 3 * ν * a ^ 2 / (2 * v ^ 2) + 3 * a / v + 3 / ν := by
  have hu : 2 * v ^ 2 / (3 * ν) * time ≤ a ^ 2 + 2 * a * v / ν + 2 * v ^ 2 / ν ^ 2 := by
    linarith
  have hp : 0 < 2 * v ^ 2 / (3 * ν) := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ a ^ 2 + 2 * a * v / ν + 2 * v ^ 2 / ν ^ 2 := hu
    _ = _ := by field_simp [hv.ne', hν.ne']

/-- Even decay of the entire uncollected neutron population leaves enough
tagged energy for a positive late readout in the conservative carrier
model. The reserve and all non-startup grid draw use the same paid pairs. -/
theorem late_recovery {K betaQ neutrino tagged heat U aux net : ℝ}
    (hK : 13.47 ≤ K) (hQ : 0.782 ≤ betaQ) (hν : neutrino ≤ 0.949)
    (hreserve : min K (K + betaQ - neutrino) ≤ tagged)
    (hheat : 0.9 * 0.99 * 0.04 * 1000 * tagged ≤ heat)
    (hU : U ≤ 94) (haux : aux ≤ 1) (hnet : 0.4 * heat - 2 * U - aux ≤ net) :
    0.60 < net := by
  have ht : 13.30 ≤ tagged := (le_min (by linarith) (by linarith)).trans hreserve
  linarith

/-- Narrowing only the permitted N-275 temperature transition and increasing
its physical dilation pays for all startup, including the cold volume. The
postprocessed energy return is required only on the protected hot births. -/
theorem cold_edge_late_recovery {heat startup aux net : ℝ}
    (hheat : 0.9 * 0.99 * 0.04 * 13300 * 0.699 ^ 2 ≤ heat)
    (hu : startup ≤ 94 * 0.701 ^ 2 + 0.6 * (1e13 / 5e19) * 1.00034 ^ 2)
    (haux : aux ≤ 0.2) (hn : 0.4 * heat - 2 * startup - aux ≤ net) : 0.0577 < net := by
  linarith

end PlasmaLean.Design.LocalEnergyEscape
