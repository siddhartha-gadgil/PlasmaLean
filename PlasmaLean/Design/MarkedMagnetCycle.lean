/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.ToroidalTransverseVirial
public import PlasmaLean.Theory.Contract.PulseGain
import Mathlib.Tactic

/-! # All-product return and whole-vessel magnetic energy of the marked burn

Per-vessel normalized energies divide joules by `n₀ V α`, where `α` converts
keV to joules. Heating inventory is counted by the actual initial pairs. The
stored field leads to a grid debit only under a specified recovery ledger.
-/

public section
namespace PlasmaLean.Design.MarkedMagnetCycle

open MeasureTheory

/-- Volume-mean magnetic energy bounds the squared normalized toroidal
cut flux regardless of the currents inside the magnetically bounded vessel. -/
theorem flux_energy {X : Type*} [MeasurableSpace X] (vol : Measure X)
    [IsProbabilityMeasure vol] (w toroidal strengthSq : X → ℝ)
    (hw : ∀ᵐ x ∂vol, |w x| ≤ 1) (hi : Integrable (fun x => w x * toroidal x) vol)
    (ht : Integrable (fun x => toroidal x ^ 2) vol) (hS : Integrable strengthSq vol)
    (hpart : ∀ᵐ x ∂vol, toroidal x ^ 2 ≤ strengthSq x) {F : ℝ}
    (hflux : F = ∫ x, w x * toroidal x ∂vol) : F ^ 2 ≤ ∫ x, strengthSq x ∂vol := by
  rw [hflux]
  exact (Equilibrium.ToroidalTransverseVirial.flux_mean_square vol w toroidal hw hi ht).trans
    (integral_mono_ae ht hS hpart)

/-- SI to keV per full-vessel reference pair, with the physical CODATA
upper bound on the permeability. A lower bound on normalized cut flux
alone supplies this energy requirement. -/
theorem magnet_per_nominal_pair {F μ stored : ℝ} (hf : 4.999 ≤ F)
    (hμ : μ ≤ 0.000001257) (he : 0 ≤ stored)
    (hfield : F ^ 2 ≤ 2 * μ * (5e19 * 1.602176634e-16) * stored) : 1240 < stored := by
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.999) hf 2
  have hm := mul_le_mul_of_nonneg_right hμ he
  linarith only [hs, hm, hfield]

/-- Even the complete initial thermal inventory and every enabled nuclear
product cannot produce more than the full energy return at the specified
thermal and heating efficiencies. Inputs are per initially loaded pair. -/
theorem all_product_gate {b U heat η draw surplus : ℝ}
    (hu : 90 ≤ U) (hq : heat ≤ 18400 * b + U) (hh : 0 ≤ heat)
    (hη : η ≤ 0.4) (hstart : 2 * U ≤ draw) (hnet : surplus ≤ η * heat - draw) :
    surplus ≤ 7360 * b - 144 := by
  linarith only [hu, hq, mul_le_mul_of_nonneg_right hη hh, hstart, hnet]

/-- Normalize an actual history by the whole vessel. Equal power density
in different parts of the device is unnecessary; only the total number
of initially loaded pairs and the total number of primary events matter. -/
theorem volume_gate {f s surplus : ℝ} (hf : 0 ≤ f) (hu : s ≤ 150.4)
    (h : surplus ≤ f * s) : surplus ≤ f * 150.4 :=
  h.trans (mul_le_mul_of_nonneg_left hu hf)

/-- The two candidate upper bounds on the heated volume yield distinct
maximum fractions of the actual stored field that each fresh gate can pay. -/
theorem four_percent_fraction {f surplus field : ℝ} (hf : f ≤ 0.286)
    (h : surplus ≤ f * 150.4) (hfield : 1240 ≤ field) :
    surplus < 0.035 * field ∧ (f ≤ 0.273 → surplus < 0.03312 * field) := by
  constructor
  · linarith only [hf, h, hfield]
  · intro hsmall
    linarith only [hsmall, h, hfield]

/-- An arbitrary finite campaign can weight different burn fractions and
loaded particle inventories. An additive allowance in each gate accounts
for any other specified recovered energy in the same units. -/
theorem campaign_budget {ι : Type*} (s : Finset ι) (f b extra gain : ι → ℝ)
    {net debit : ℝ} (hg : ∀ i ∈ s, gain i ≤ f i * (7360 * b i - 144) + extra i)
    (hnet : net + debit ≤ ∑ i ∈ s, gain i) :
    net + debit ≤ ∑ i ∈ s, (f i * (7360 * b i - 144) + extra i) :=
  hnet.trans (Finset.sum_le_sum hg)

/-- Positive net after a prescribed unrecovered magnetic charge requires a
minimum common burn fraction; the normalized field floor enters once. -/
theorem burn_threshold {f n b debitFraction field net : ℝ} (hf : 0 < f) (hn : 0 < n)
    (hdebitFraction : 0 ≤ debitFraction) (hu : 1240 ≤ field) (hpos : 0 < net)
    (hledger : net + debitFraction * field ≤ n * f * (7360 * b - 144)) :
    (1240 * debitFraction / (n * f) + 144) / 7360 < b := by
  have hdebit := mul_le_mul_of_nonneg_left hu hdebitFraction
  have h : 1240 * debitFraction / (n * f) < 7360 * b - 144 := by
    apply (div_lt_iff₀ (mul_pos hn hf)).mpr
    linarith only [hdebit, hpos, hledger]
  linarith only [h]

/-- One full unrecovered charge cannot be repaid by 28 new four-percent
gates at the coarse volume cap or by 30 at the certified radius cap. -/
theorem fresh_gates {count : ℕ} {field net : ℝ} (hf : 1240 ≤ field) (hn : 0 ≤ net) :
    (net + field ≤ (count : ℝ) * (0.286 * 150.4) → 29 ≤ count) ∧
    (net + field ≤ (count : ℝ) * (0.273 * 150.4) → 31 ≤ count) := by
  constructor
  · intro h
    by_contra! bad
    have h28 : (count : ℝ) ≤ 28 := by exact_mod_cast (show count ≤ 28 by omega)
    linarith only [hf, hn, h, h28]
  · intro h
    by_contra! bad
    have h30 : (count : ℝ) ≤ 30 := by exact_mod_cast (show count ≤ 30 by omega)
    linarith only [hf, hn, h, h30]

/-- The strict full-charge deficit excludes the project's actual positive
net-electric pulse goal under either maintenance status. -/
theorem no_single_gate {scaledNet scale surplus field net target : ℝ}
    (hnet : scaledNet = scale * net) (hs : 0 < scale)
    (hg : surplus < field) (hb : scaledNet + field ≤ surplus) (ht : 0 < target)
    (maintained : Prop) (fusion start sustain : ℝ) :
    ¬ (Contract.PulseGoal.netElectric target ht).Met maintained fusion start sustain net := by
  intro achieved
  have hp := mul_pos hs (ht.trans_le achieved.2)
  linarith only [hnet, hg, hb, hp]

/-- Even crediting the entire beta Q of all original tritium decaying
within a year, a half-life above twelve years adds too little to allow
thirty fresh gates under the narrow radius bound. -/
theorem year_tritium_robust {fraction surplus : ℝ} (hf : fraction ≤ 1 / 12)
    (hs : surplus ≤ 150.4 + 0.4 * 18.7 * fraction) :
    30 * (0.273 * surplus) < 1240 := by
  linarith only [hf, hs]

end PlasmaLean.Design.MarkedMagnetCycle
