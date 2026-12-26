/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ExteriorBurnBudget
import Mathlib.Tactic

/-! # Scalar pressure production required outside a protected core -/

public section
namespace PlasmaLean.Design.ExteriorPressureProduction

open MeasureTheory Set

/-- Subtract the measured fixed-volume core balance. Signs price actual
net import into the exterior positively, including flux across the cut. -/
theorem exterior_ledger {V Vc a b core exterior incoming : ℝ}
    (whole : V * (b - a) = core + exterior + incoming)
    (coreBalance : core = Vc * (b - a)) :
    exterior + incoming = (V - Vc) * (b - a) := by linarith

/-- A radial polar moment is invariant under magnetic specular
transport whenever the actual transport map preserves its radius and
the full phase-space measure. -/
theorem transported_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {flow : X ≃ᵐ X} (pres : MeasurePreserving flow μ μ)
    {radius start finish : X → ℝ} {weight : ℝ → ℝ}
    (energy : ∀ᵐ x ∂μ, radius (flow x) = radius x)
    (transport : ∀ᵐ x ∂μ, finish (flow x) = start x) :
    (∫ x, weight (radius x) * finish x ∂μ) = ∫ x, weight (radius x) * start x ∂μ := by
  rw [← pres.integral_comp' (fun x => weight (radius x) * finish x)]
  apply integral_congr_ae
  filter_upwards [energy, transport] with x hr hf
  rw [hr, hf]

theorem no_closed_collisionless_exterior {V Vc a b exterior : ℝ}
    (volume : Vc < V) (rise : a < b)
    (required : exterior = (V - Vc) * (b - a)) (passive : exterior = 0) : False := by
  linarith only [required, passive, mul_pos (sub_pos.mpr volume) (sub_pos.mpr rise)]

/-- At one of the two windows even the volume mean of an arbitrary
source-free exterior differs from its required pressure by this amount. -/
theorem mean_error {early late p₀ p₁ error : ℝ}
    (initial : early ≤ 480665) (terminal : 640000 < late)
    (passive : p₀ = p₁) (first : |p₀ - early| ≤ error)
    (last : |p₁ - late| ≤ error) : 79667.5 < error := by
  linarith only [initial, terminal, passive, (abs_le.mp first).2, (abs_le.mp last).1]

/-- A limiting Lorentz factor reduces the ability of a matched BGK
target to increase raw scalar pressure at the same laboratory energy. -/
theorem matched_source_cap {p fast U matched k : ℝ}
    (matchedEnergy : 1.5 * matched ≤ U)
    (stock : U ≤ 1.5 * (1 + k) * (p - fast) + 3 * fast) :
    matched - p ≤ k * p + (1 - k) * fast := by linarith

/-- Integrate the logarithmic rate of the actual pressure. This
allows spatially varying collision rates through the supplied mean. -/
theorem log_exposure {h slope rate : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (positive : ∀ t ∈ uIcc a b, h t ≠ 0)
    (derivative : ∀ t ∈ uIcc a b, HasDerivAt h (slope t) t)
    (growth : ∀ t ∈ Icc a b, slope t / h t ≤ rate t)
    (si : IntervalIntegrable (fun t => slope t / h t) volume a b)
    (ri : IntervalIntegrable rate volume a b) :
    Real.log (h b) - Real.log (h a) ≤ ∫ t in a..b, rate t := by
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.log (h t)) (fun t ht => (derivative t ht).log (positive t ht)) si
  rw [← identity]
  exact intervalIntegral.integral_mono_on ordered si ri growth

theorem finite_exposure : 0.286 < Real.log ((640000 : ℝ) / 480665) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  apply (Real.exp_bound' (x := 0.286) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans_lt
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cold_and_fractional_rate :
    (0.286 : ℝ) / ((1.0062 - 1) / (1.0062 + 1)) > 92.5 ∧
    (0.19 : ℝ) * 1.5 < 0.286 := by norm_num

/-- Bounds on the conditional net energy and the two parent defects,
in keV, give an upper bound on the expected reaction pressure. -/
theorem reaction_price {net parentDefect alphaDefect pressure : ℝ}
    (energy : net ≤ 3562) (parents : parentDefect ≤ 0.023) (alpha : 0 ≤ alphaDefect)
    (trace : 1.5 * pressure = net + parentDefect - alphaDefect) :
    pressure < 2375 := by linarith

theorem reaction_inventory {births : ℝ}
    (required : 159335 ≤ 2375 * 1.602176634e-16 * births) : 4.18e17 < births := by linarith

theorem negligible_cold_reaction {reactions : ℝ} (yield : reactions ≤ 4.35e10) :
    2375 * 1.602176634e-16 * reactions < 0.0166 := by linarith

end PlasmaLean.Design.ExteriorPressureProduction
