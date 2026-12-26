/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Fusion
public import PlasmaLean.Theory.Contract.PulseGain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Pressure needed for a charged-start D–T pulse on the tilted sheet

All integrals use the physical space-time measure of the burning plasma.
Density, composition and temperature may vary in space and time. The actual
sheet pressure, energy billed at startup, reactivity law and electrical
accounting bounds are explicit hypotheses.
-/

public section
noncomputable section
namespace PlasmaLean.Design.TiltedPulseGain

open PlasmaLean.Fusion PlasmaLean.Contract MeasureTheory Set

private def covered (C upper : ℚ) : ℚ → List ReactivityWindow → Prop
  | lower, [] => upper ≤ lower
  | lower, w :: ws => w.lo ≤ lower ∧ 0 ≤ w.lo ∧ w.svHi ≤ C * w.lo ^ 2 ∧
      covered C upper w.hi ws

private theorem covered_bound {C upper : ℚ} (hC : 0 ≤ C) (sv : ℝ → ℝ) {T : ℝ}
    (ws : List ReactivityWindow) (lower : ℚ)
    (hc : covered C upper lower ws) (hlo : (lower : ℝ) ≤ T)
    (hh : ∀ w ∈ ws, w.Holds sv) (nonemptyEnd : T < upper) : sv T ≤ C * T ^ 2 := by
  induction ws generalizing lower with
  | nil =>
    change upper ≤ lower at hc
    have : (upper : ℝ) ≤ lower := by exact_mod_cast hc
    linarith
  | cons w ws ih =>
    obtain ⟨hl, hp, hcap, ht⟩ := hc
    by_cases hw : T ≤ w.hi
    · have hwlo : (w.lo : ℝ) ≤ T := le_trans (by exact_mod_cast hl) hlo
      have hwp : (0 : ℝ) ≤ w.lo := by exact_mod_cast hp
      have hcp : (0 : ℝ) ≤ C := by exact_mod_cast hC
      have hc' : (w.svHi : ℝ) ≤ (C : ℝ) * (w.lo : ℝ) ^ 2 := by exact_mod_cast hcap
      exact ((hh w (by simp) T hwlo hw).2.trans hc').trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwp hwlo 2) hcp)
    · exact ih w.hi ht (le_of_not_ge hw) (fun w' hw' => hh w' (by simp [hw']))

/-- Across the full project's 1–100 keV empirical window, the supremum
of reactivity divided by squared temperature is at most 1.46×10⁻²⁴ in SI
reactivity units with the numerical temperature expressed in keV. -/
theorem reactivity_over_temperature_sq (sv : ℝ → ℝ) [BoschHaleDT sv] {T : ℝ}
    (hlo : 1 ≤ T) (hhi : T ≤ 100) : sv T ≤ 1.46e-24 * T ^ 2 := by
  by_cases hend : T = 100
  · subst T
    have hw := (BoschHaleDT.windows (sv := sv) ⟨80, 100, 8.363e-22, 8.927e-22⟩
      (by simp [boschHaleWindows]) 100 (by norm_num) (by norm_num)).2
    norm_num at hw ⊢
    linarith
  have cert : covered 1.46e-24 100 1 boschHaleWindows := by
    norm_num [covered, boschHaleWindows]
  exact_mod_cast covered_bound (by norm_num : (0 : ℚ) ≤ 1.46e-24) sv
    boschHaleWindows 1 cert (by exact_mod_cast hlo)
    (BoschHaleDT.windows (sv := sv)) (by exact_mod_cast lt_of_le_of_ne hhi hend)

/-- A pointwise ceiling allowing unequal D/T densities, positive impurities,
local temperature variation and a linear cold-edge reactivity term L*T.
N caps the local total fuel density. -/
theorem local_rate_bound {d tr T R p C L N : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ tr) (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hN : d + tr ≤ N) (hpress : 2 * (d + tr) * (keV * T) ≤ p)
    (hrate : R ≤ C * T ^ 2 + L * T) :
    16 * keV ^ 2 * (d * tr * R) ≤ C * p ^ 2 + 2 * keV * p * (L * N) := by
  have hj : 0 < keV := by norm_num [keV]
  have hs := add_nonneg hd ht
  have hp0 : 0 ≤ 2 * (d + tr) * (keV * T) := by positivity
  have hpair : 4 * d * tr ≤ (d + tr) ^ 2 := by nlinarith [sq_nonneg (d - tr)]
  have h1 := mul_le_mul_of_nonneg_left hrate (show 0 ≤ 16 * keV ^ 2 * (d * tr) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hpair
    (show 0 ≤ 4 * keV ^ 2 * (C * T ^ 2 + L * T) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hpress 2) hC
  have h4 := mul_le_mul hN hpress hp0 (hs.trans hN)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * keV * L by positivity)
  linarith only [h1, h2, h3, h5]

/-- Space-time integrated fusion ceiling. The edge term is the actual
space-time average of its linear reactivity coefficient times density cap.
The burning core has volume V and duration τ. -/
theorem integrated_fusion_bound {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {rate edge : X → ℝ} {p C V τ W fusion : ℝ}
    (hp : 0 ≤ p) (hVτ : ν.real univ = V * τ)
    (hr : Integrable rate ν) (he : Integrable edge ν)
    (localCap : ∀ᵐ x ∂ν, 16 * keV ^ 2 * rate x ≤ C * p ^ 2 + 2 * keV * p * edge x)
    (hEdge : (∫ x, edge x ∂ν) ≤ V * τ * W)
    (hFusion : fusion ≤ fusionEnergy * ∫ x, rate x ∂ν) :
    16 * keV ^ 2 * fusion ≤ fusionEnergy * V * τ * (C * p ^ 2 + 2 * keV * p * W) := by
  have hj : 0 < keV := by norm_num [keV]
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  have hi := integral_mono_ae (hr.const_mul (16 * keV ^ 2))
    ((integrable_const (C * p ^ 2)).add (he.const_mul (2 * keV * p))) localCap
  simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_const (C * p ^ 2))
    (he.const_mul (2 * keV * p)), integral_const, smul_eq_mul, hVτ] at hi
  have he' := mul_le_mul_of_nonneg_left hEdge (show 0 ≤ 2 * keV * p by positivity)
  have hr' : 16 * keV ^ 2 * (∫ x, rate x ∂ν) ≤
      V * τ * (C * p ^ 2 + 2 * keV * p * W) := by linarith only [hi, he']
  linarith only [mul_le_mul_of_nonneg_left hr' hE,
    mul_le_mul_of_nonneg_left hFusion (show 0 ≤ 16 * keV ^ 2 by positivity)]

/-- Positive net electrical output, with initial plasma thermal energy
charged and no external heating credited as generated electricity, requires
this pressure-duration inequality, regardless of transport or stability. -/
theorem positive_export_requires {V τ p C W ηHeat ηElec fusion gross draw : ℝ}
    (hV : 0 < V) (hp : 0 < p) (hh : 0 < ηHeat) (he : 0 ≤ ηElec)
    (startup : 3 / 2 * p * V ≤ ηHeat * draw)
    (noOtherCredit : gross ≤ ηElec * fusion) (exporting : draw < gross)
    (cap : 16 * keV ^ 2 * fusion ≤ fusionEnergy * V * τ * (C * p ^ 2 + 2 * keV * p * W)) :
    24 * keV ^ 2 < ηHeat * ηElec * fusionEnergy * τ * (C * p + 2 * keV * W) := by
  have hpaid := startup.trans_lt ((mul_lt_mul_of_pos_left exporting hh).trans_le
    (mul_le_mul_of_nonneg_left noOtherCredit hh.le))
  have hj : 0 < keV := by norm_num [keV]
  apply lt_of_mul_lt_mul_right (a := p * V) _ (mul_nonneg hp.le hV.le)
  linarith only [mul_lt_mul_of_pos_left hpaid (show 0 < 16 * keV ^ 2 by positivity),
    mul_le_mul_of_nonneg_left cap (mul_nonneg hh.le he)]

/-- If the delivered fusion energy is used as the numerator of absorbed
gain, the volume cancels also for nonuniform or time-dependent histories. -/
theorem absorbed_gain_requires {V τ p C W Q fusion start sustain net : ℝ} {holds : Prop}
    (hV : 0 < V) (hp : 0 < p) (hQ : 0 < Q) (startup : 3 / 2 * p * V ≤ start)
    (met : (PulseGoal.absorbedGain Q hQ).Met holds fusion start sustain net)
    (cap : 16 * keV ^ 2 * fusion ≤ fusionEnergy * V * τ * (C * p ^ 2 + 2 * keV * p * W)) :
    24 * keV ^ 2 * Q ≤ fusionEnergy * τ * (C * p + 2 * keV * W) := by
  have hs := met.2.2.1
  have hgain := met.2.2.2.2
  have hpaid : Q * (3 / 2 * p * V) ≤ fusion :=
    (mul_le_mul_of_nonneg_left (by linarith : 3 / 2 * p * V ≤ start + sustain) hQ.le).trans hgain
  have hj : 0 < keV := by norm_num [keV]
  apply le_of_mul_le_mul_right _ (mul_pos hp hV)
  linarith only [mul_le_mul_of_nonneg_left hpaid (show 0 ≤ 16 * keV ^ 2 by positivity), cap]

/-- Sixteen-second ideal-positive-export pressure floor, valid across the
covered temperature band, allowing perfect electrical conversion. -/
theorem sixteen_second_pressure {p : ℝ}
    (necessary : 24 * keV ^ 2 < fusionEnergy * 16 * (1.46e-24 * p)) : 9358.53 < p := by
  norm_num [fusionEnergy, keV] at necessary
  linarith only [necessary]

/-- At 5 T and a heater/converter product of 0.20 the same 16 s pulse
requires a finite positive reference beta, including all startup energy. -/
theorem sixteen_second_beta {p μ β : ℝ} (hp : 0 < p) (hμ : 1.25663e-6 ≤ μ)
    (hβ : 25 * β = 2 * μ * p)
    (necessary : 24 * keV ^ 2 < 0.2 * fusionEnergy * 16 * (1.46e-24 * p)) :
    46792.65 < p ∧ 0.004704 < β := by
  norm_num [fusionEnergy, keV] at necessary
  have hp' : 46792.65 < p := by linarith only [necessary]
  exact ⟨hp', by linarith only [mul_le_mul_of_nonneg_right hμ hp.le, hp', hβ]⟩

/-- The actual positive-export contract fails below the beta threshold on
the 5 T, 16 s core, with a heater/converter efficiency product at most 0.2
and the covered fusion energy charged to this cycle. -/
theorem no_net_goal_below_beta {V p μ β ηHeat ηElec fusion gross draw : ℝ}
    {target start sustain : ℝ} {holds : Prop} (hTarget : 0 < target)
    (hV : 0 < V) (hp : 0 < p) (hh : 0 < ηHeat) (he : 0 ≤ ηElec)
    (hη : ηHeat * ηElec ≤ 0.2) (hμ : 1.25663e-6 ≤ μ) (hβ : 25 * β = 2 * μ * p)
    (lowBeta : β ≤ 0.004704) (startup : 3 / 2 * p * V ≤ ηHeat * draw)
    (credit : gross ≤ ηElec * fusion)
    (cap : 16 * keV ^ 2 * fusion ≤ fusionEnergy * V * 16 * (1.46e-24 * p ^ 2)) :
    ¬ (PulseGoal.netElectric target hTarget).Met holds fusion start sustain (gross - draw) := by
  intro met
  have hnet : target ≤ gross - draw := met.2
  have hcap : 16 * keV ^ 2 * fusion ≤
      fusionEnergy * V * 16 * (1.46e-24 * p ^ 2 + 2 * keV * p * 0) := by simpa using cap
  have h := positive_export_requires hV hp hh he startup credit (by linarith) hcap
  simp only [mul_zero, add_zero] at h
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  have hl := mul_le_mul_of_nonneg_right hη
    (show 0 ≤ fusionEnergy * 16 * (1.46e-24 * p) by positivity)
  have necessary : 24 * keV ^ 2 < 0.2 * fusionEnergy * 16 * (1.46e-24 * p) := by
    linarith only [h, hl]
  exact (sixteen_second_beta hp hμ hβ necessary).2.not_ge lowBeta

/-- At the 4 m / 5 T marked core, combine the small-current ideal
instability cone with the 16 s necessary gain condition. The cone is
explicitly supplied for this interface and its asymptotic regime. -/
theorem stable_export_current_floor {p current : ℝ}
    (outsideCone : (4 / 5 : ℝ) * p < |current|)
    (necessary : 24 * keV ^ 2 < 0.2 * fusionEnergy * 16 * (1.46e-24 * p)) :
    37434.12 < |current| := by
  norm_num [fusionEnergy, keV] at necessary
  linarith only [necessary, outsideCone]

end PlasmaLean.Design.TiltedPulseGain
