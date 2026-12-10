/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-!
# Finite-pulse inventory and thermal-energy budgets

Integrating each rate gives particles for an inventory balance or joules for an energy balance.
The floor must hold throughout the specified pulse. The effective-ripple test assumes a
dimensional loss-rate envelope for the particular species, profiles and collisional regime.
-/

@[expose] public section

namespace PlasmaLean.Contract

open MeasureTheory Set

/-- A physical rate integrable over the pulse from zero to T. -/
structure PulseRate (T : ℝ) where
  rate : ℝ → ℝ
  integrable : IntervalIntegrable rate volume 0 T

namespace PulseRate

/-- Cumulative amount over the prefix ending at t. -/
noncomputable def total {T : ℝ} (p : PulseRate T) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p.rate s

/-- A constant supply or loss rate. -/
def const (T rate : ℝ) : PulseRate T :=
  ⟨fun _ => rate, intervalIntegrable_const⟩

@[simp] theorem const_rate (T rate t : ℝ) : (const T rate).rate t = rate := rfl

@[simp] theorem total_const (T rate t : ℝ) : (const T rate).total t = t * rate := by
  simp [total, const]

@[simp] theorem total_zero {T : ℝ} (p : PulseRate T) : p.total 0 = 0 := by
  simp [total]

theorem intervalIntegrable_prefix {T t : ℝ} (p : PulseRate T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable p.rate volume 0 t := by
  apply p.integrable.mono_set
  rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  exact fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩

/-- Ordering rates over a pulse orders their integrals over every physical prefix. -/
theorem total_mono {T : ℝ} (p q : PulseRate T)
    (h : ∀ s ∈ Icc 0 T, p.rate s ≤ q.rate s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    p.total t ≤ q.total t :=
  intervalIntegral.integral_mono_on ht.1 (p.intervalIntegrable_prefix ht)
    (q.intervalIntegrable_prefix ht) (fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩)

end PulseRate

/-- The initial reserve and cumulative supply remaining above the floor after other losses. -/
noncomputable def residualAllowance {T : ℝ} (initial floor : ℝ)
    (supply otherLoss : PulseRate T) (t : ℝ) : ℝ :=
  initial + supply.total t - otherLoss.total t - floor

/-- With constant supply and other losses, spending the initial reserve evenly adds
exactly (initial − floor)/T to the allowable constant loss rate. -/
theorem constant_allowance_fits_iff {T initial floor supplyRate otherRate allowanceRate : ℝ}
    (hT : 0 < T) (hfloor : floor ≤ initial) :
    (∀ t ∈ Icc 0 T, (PulseRate.const T allowanceRate).total t ≤
      residualAllowance initial floor
        (PulseRate.const T supplyRate) (PulseRate.const T otherRate) t) ↔
      allowanceRate ≤ supplyRate - otherRate + (initial - floor) / T := by
  simp only [residualAllowance, PulseRate.total_const]
  constructor
  · intro h
    have he := h T ⟨hT.le, le_rfl⟩
    have hp : (allowanceRate - supplyRate + otherRate) * T ≤ initial - floor := by
      linarith only [he]
    have hdiv := (le_div_iff₀ hT).2 hp
    linarith only [hdiv]
  · intro h t ht
    have hdiv : allowanceRate - supplyRate + otherRate ≤ (initial - floor) / T := by
      linarith only [h]
    have hp := (le_div_iff₀ hT).1 hdiv
    by_cases hr : 0 ≤ allowanceRate - supplyRate + otherRate
    · linarith only [hp, mul_le_mul_of_nonneg_left ht.2 hr]
    · linarith only [hfloor, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) ht.1]

/-- Conservation of the inventory or stored energy, including the neoclassical loss channel. -/
def PulseBalance {T : ℝ} (X : ℝ → ℝ) (supply otherLoss neoLoss : PulseRate T) : Prop :=
  ∀ t ∈ Icc 0 T, X t = X 0 + supply.total t - otherLoss.total t - neoLoss.total t

/-- Conservation gives an exact necessary and sufficient allowance on every prefix. -/
theorem pulse_floor_iff {T : ℝ} (X : ℝ → ℝ) (floor : ℝ)
    (supply otherLoss neoLoss : PulseRate T) (balance : PulseBalance X supply otherLoss neoLoss) :
    (∀ t ∈ Icc 0 T, floor ≤ X t) ↔
      ∀ t ∈ Icc 0 T, neoLoss.total t ≤ residualAllowance (X 0) floor supply otherLoss t := by
  constructor <;> intro h t ht <;> specialize h t ht <;> have hb := balance t ht
  · unfold residualAllowance
    linarith
  · unfold residualAllowance at h
    linarith

/-- A realizable upper envelope for the loss rate suffices if each integral fits the budget. -/
theorem pulse_floor_of_upper_bound {T : ℝ} (X : ℝ → ℝ) (floor : ℝ)
    (supply otherLoss neoLoss upper : PulseRate T)
    (balance : PulseBalance X supply otherLoss neoLoss)
    (bound : ∀ s ∈ Icc 0 T, neoLoss.rate s ≤ upper.rate s)
    (fits : ∀ t ∈ Icc 0 T, upper.total t ≤ residualAllowance (X 0) floor supply otherLoss t) :
    ∀ t ∈ Icc 0 T, floor ≤ X t :=
  (pulse_floor_iff X floor supply otherLoss neoLoss balance).2
    fun t ht => (neoLoss.total_mono upper bound ht).trans (fits t ht)

/-- Dimensional loss rate in a 1/ν envelope. K/ν has units of particles/s or watts,
according to the balance, and the effective ripple is dimensionless. -/
noncomputable def oneOverNuLoss (K epsilon nu : ℝ) : ℝ := K * epsilon ^ (3 / 2 : ℝ) / nu

/-- Inverting the loss-rate allowance yields an explicit threshold on effective ripple. -/
theorem oneOverNu_le_iff {K epsilon nu allowance : ℝ} (hK : 0 < K) (hε : 0 ≤ epsilon)
    (hν : 0 < nu) (ha : 0 ≤ allowance) :
    oneOverNuLoss K epsilon nu ≤ allowance ↔
      epsilon ≤ (allowance * nu / K) ^ (2 / 3 : ℝ) := by
  have hb : 0 ≤ allowance * nu / K := by positivity
  have inverse : ((allowance * nu / K) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      allowance * nu / K := by
    rw [← Real.rpow_mul hb]
    norm_num
  calc
    oneOverNuLoss K epsilon nu ≤ allowance ↔
        epsilon ^ (3 / 2 : ℝ) ≤ allowance * nu / K := by
      rw [oneOverNuLoss, div_le_iff₀ hν, le_div_iff₀ hK, mul_comm K]
    _ ↔ epsilon ^ (3 / 2 : ℝ) ≤ ((allowance * nu / K) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [inverse]
    _ ↔ epsilon ≤ (allowance * nu / K) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_iff hε (Real.rpow_nonneg hb _) (by norm_num)

/-- Integrate the ripple criterion over every prefix. The collisional model must separately
bound the actual loss rate, and the allowance rate must have the same physical units. -/
theorem oneOverNu_total_le {T : ℝ} (neoLoss allowance : PulseRate T) (K epsilon nu : ℝ → ℝ)
    (signs : ∀ s ∈ Icc 0 T, 0 < K s ∧ 0 ≤ epsilon s ∧ 0 < nu s ∧ 0 ≤ allowance.rate s)
    (model : ∀ s ∈ Icc 0 T, neoLoss.rate s ≤ oneOverNuLoss (K s) (epsilon s) (nu s))
    (ripple : ∀ s ∈ Icc 0 T, epsilon s ≤ (allowance.rate s * nu s / K s) ^ (2 / 3 : ℝ)) :
    ∀ t ∈ Icc 0 T, neoLoss.total t ≤ allowance.total t := by
  intro t ht
  apply neoLoss.total_mono allowance _ ht
  intro s hs
  obtain ⟨hK, hε, hν, ha⟩ := signs s hs
  exact (model s hs).trans ((oneOverNu_le_iff hK hε hν ha).2 (ripple s hs))

/-- Compare the prefix integrals furnished by the 1/ν estimate to the physical residual. -/
theorem pulse_floor_of_oneOverNu {T : ℝ} (X : ℝ → ℝ) (floor : ℝ)
    (supply otherLoss neoLoss allowance : PulseRate T) (K epsilon nu : ℝ → ℝ)
    (balance : PulseBalance X supply otherLoss neoLoss)
    (signs : ∀ s ∈ Icc 0 T, 0 < K s ∧ 0 ≤ epsilon s ∧ 0 < nu s ∧ 0 ≤ allowance.rate s)
    (model : ∀ s ∈ Icc 0 T, neoLoss.rate s ≤ oneOverNuLoss (K s) (epsilon s) (nu s))
    (ripple : ∀ s ∈ Icc 0 T, epsilon s ≤ (allowance.rate s * nu s / K s) ^ (2 / 3 : ℝ))
    (fits : ∀ t ∈ Icc 0 T, allowance.total t ≤ residualAllowance (X 0) floor supply otherLoss t) :
    ∀ t ∈ Icc 0 T, floor ≤ X t :=
  (pulse_floor_iff X floor supply otherLoss neoLoss balance).2 fun t ht =>
    (oneOverNu_total_le neoLoss allowance K epsilon nu signs model ripple t ht).trans (fits t ht)

/-- A constant operating point with specified supply and other losses gives a ripple
threshold directly in terms of the balance, the floor, and the pulse duration. -/
theorem pulse_floor_of_constant_oneOverNu {T floor supplyRate otherRate K epsilon nu : ℝ}
    (X : ℝ → ℝ) (neoLoss : PulseRate T) (hT : 0 < T) (hfloor : floor ≤ X 0)
    (balance : PulseBalance X (PulseRate.const T supplyRate) (PulseRate.const T otherRate) neoLoss)
    (hK : 0 < K) (hε : 0 ≤ epsilon) (hν : 0 < nu)
    (ha : 0 ≤ supplyRate - otherRate + (X 0 - floor) / T)
    (model : ∀ s ∈ Icc 0 T, neoLoss.rate s ≤ oneOverNuLoss K epsilon nu)
    (ripple : epsilon ≤ ((supplyRate - otherRate + (X 0 - floor) / T) * nu / K) ^ (2 / 3 : ℝ)) :
    ∀ t ∈ Icc 0 T, floor ≤ X t := by
  let a := supplyRate - otherRate + (X 0 - floor) / T
  apply pulse_floor_of_upper_bound X floor _ _ neoLoss (PulseRate.const T a) balance
  · exact fun s hs => (model s hs).trans ((oneOverNu_le_iff hK hε hν ha).2 ripple)
  · exact (constant_allowance_fits_iff hT hfloor).2 le_rfl

/-- With supply 2t and loss 2, the stored energy returns to 2 after falling to 1.
The endpoint alone would certify the wrong conclusion for the floor 3/2. -/
theorem endpoint_recovery_after_breach :
    ∃ (supply : PulseRate 2) (X : ℝ → ℝ),
      (∀ s : ℝ, supply.rate s = 2 * s) ∧
      PulseBalance X supply (PulseRate.const 2 0) (PulseRate.const 2 2) ∧
      X 0 = 2 ∧ X 1 = 1 ∧ X 2 = 2 ∧ ¬ (∀ t ∈ Icc (0 : ℝ) 2, 3 / 2 ≤ X t) := by
  let supply : PulseRate 2 :=
    ⟨fun s : ℝ => 2 * s, (continuous_const.mul continuous_id).intervalIntegrable 0 2⟩
  let X : ℝ → ℝ := fun t => 2 + t ^ 2 - 2 * t
  refine ⟨supply, X, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have integral : supply.total t = t ^ 2 := by
      change (∫ s in (0 : ℝ)..t, (2 : ℝ) * s) = t ^ 2
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    simp [X, integral, mul_comm]
  · norm_num [X]
  · norm_num [X]
  · norm_num [X]
  · intro h
    have h1 := h 1 (by constructor <;> norm_num)
    norm_num [X] at h1

end PlasmaLean.Contract
