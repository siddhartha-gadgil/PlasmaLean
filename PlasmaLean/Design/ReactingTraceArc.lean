/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.EvolvingThermalPedestal
public import PlasmaLean.Design.ShapedThermalTraceArc
public import PlasmaLean.Design.KineticWallImpulse
public import PlasmaLean.Design.IgnitionForceBalance
import Mathlib.Tactic

/-!
# What a reacting core does to an initially pressure-matched current layer

The pressure of the surviving thermal fuel and electrons gives its own
force-balance test even if fast alphas are never counted as thermal heat.
-/

public section
noncomputable section

namespace PlasmaLean.Design.ReactingTraceArc

open MeasureTheory Set Contract
open scoped Topology

/-- On an accepted pair the laboratory kinetic energy bounds the invariant
center-of-momentum kinetic energy. Units with c = 1 are used here. -/
theorem pair_energy {energy invariant momentumSq rest : ℝ}
    (ep : 0 ≤ energy) (ip : 0 ≤ invariant) (mp : 0 ≤ momentumSq)
    (shell : energy ^ 2 = invariant ^ 2 + momentumSq) :
    invariant - rest ≤ energy - rest := by
  have h : invariant ^ 2 ≤ energy ^ 2 := by linarith
  exact sub_le_sub_right ((sq_le_sq₀ ip ep).mp h) _

/-- Lower bound on the momentum trace removed from one massive parent
at the law's 200 keV incident ceiling. All energies are measured in keV. -/
theorem ion_trace {mass K : ℝ} (heavy : 1800000 ≤ mass) (pos : 0 ≤ K) (cap : K ≤ 200) :
    1.9998 * K ≤ K * (1 + mass / (mass + K)) := by
  have den : 0 < mass + K := by linarith
  have frac : 0.9998 ≤ mass / (mass + K) :=
    (le_div_iff₀ den).mpr (by linarith only [heavy, cap])
  nlinarith only [mul_le_mul_of_nonneg_right frac pos]

/-- After each selected event the two parent populations have lost a
strictly positive combined raw trace, independently of what happens to ash. -/
theorem pair_trace {d t kD kT : ℝ} (cm : 8 < kD + kT)
    (deuteron : 1.9998 * kD ≤ d) (triton : 1.9998 * kT ≤ t) :
    15.9984 < d + t := by linarith

/-- A lower bound on the actual clipped-rate expectation throughout the
interval follows from the two separate survival weights. -/
theorem uniform_burn_rate {t rate : ℝ} (gate : t ≤ 1.5)
    (physical : 0.005 * 2.10 * Real.exp (-0.18 * t) ≤ rate) :
    0.0075 < rate := by
  linarith only [Real.add_one_le_exp (-0.18 * t), gate, physical]

/-- Compare the physical burn count at any prefix with the uniformly
weighted initial rate, using the fundamental theorem of calculus. -/
theorem burn_on_prefix {b rate : ℝ → ℝ} {T : ℝ} (pos : 0 ≤ T) (gate : T ≤ 1.5)
    (start : b 0 = 0) (derivative : ∀ t ∈ uIcc 0 T, HasDerivAt b (rate t) t)
    (intg : IntervalIntegrable rate volume 0 T)
    (weights : ∀ t ∈ Icc 0 T, 0.005 * 2.10 * Real.exp (-0.18 * t) ≤ rate t) :
    0.0075 * T ≤ b T := by
  have h := KineticWallImpulse.gate_impulse pos derivative intg
    (fun t ht => (uniform_burn_rate (ht.2.trans gate) (weights t ht)).le)
  simpa only [start, sub_zero] using h

/-- No thermal refresh replaces the removed parent momentum in the exact
homogeneous comparison. Its pressure deficit is measured in pascals. -/
theorem thermal_depletion {events deficit : ℝ}
    (bound : 5e19 * events * 15.9984 * 1.602176634e-16 ≤ 3 * deficit) :
    (0.0121 ≤ events → 516 < deficit) ∧
    (∀ t : ℝ, 0 ≤ t → 0.0075 * t ≤ events → 320 * t ≤ deficit) := by
  constructor
  · intro h
    linarith only [h, bound]
  · intro t ht h
    linarith only [h, ht, bound]

/-- Pressure errors may occupy the whole control volume. The stronger homogeneous
deficit is retained on the protected subvolume inside the fixed collar. -/
theorem mean_deficit {volumeCore volumeBox deficit error mean exterior : ℝ}
    (vpos : 0 < volumeBox) (positive : 0 ≤ deficit)
    (geometry : volumeBox * (0.65 / 0.665) ^ 2 ≤ volumeCore)
    (measured : (mean - exterior) * volumeBox ≤ error * volumeBox - deficit * volumeCore) :
    mean - exterior ≤ error - 0.955 * deficit := by
  apply (mul_le_mul_iff_left₀ vpos).mp
  have fraction : 0.955 * volumeBox ≤ volumeCore := by linarith only [geometry, vpos]
  nlinarith only [measured, mul_le_mul_of_nonneg_left fraction positive]

/-- Faraday pairing with the curl-free original guide turns the magnetic
term into the mean squared field difference. It is too small to balance
the thermal pressure loss at the operating gate. -/
theorem negative_gate_virial {mean exterior fieldSq μ : ℝ}
    (pressure : mean - exterior ≤ 1 - 0.955 * 516) (perm : 1.256e-6 ≤ μ)
    (flux : fieldSq ≤ 0.001 ^ 2) :
    3 * (mean - exterior) + fieldSq / (2 * μ) < -1470 := by
  have m : fieldSq / (2 * μ) < 0.4 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Equality of the initial pressure across the composition transition still
leaves a signed virial immediately after ignition. The field error is linear
in time, so the magnetic energy defect is quadratic. -/
theorem negative_prefix_virial {mean exterior fieldSq μ t : ℝ}
    (pos : 0 < t) (gate : t ≤ 1.5) (perm : 1.256e-6 ≤ μ)
    (pressure : mean - exterior ≤ t - 0.955 * (320 * t))
    (flux : fieldSq ≤ (0.001 * t) ^ 2) :
    3 * (mean - exterior) + fieldSq / (2 * μ) < -900 * t := by
  have m : fieldSq / (2 * μ) ≤ t := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * μ)).2
    nlinarith only [flux, mul_le_mul_of_nonneg_right gate pos.le,
      mul_le_mul_of_nonneg_right perm pos.le]
  linarith only [pressure, m, pos]

/-- Averaging the actual stress over any finite part of the pulse preserves
the obstruction. Times are in seconds and the integral is in pascal-seconds. -/
theorem integrated_virial {V : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (intg : IntervalIntegrable V volume a b)
    (bound : ∀ t ∈ Icc a b, V t ≤ -900 * t) :
    (∫ t in a..b, V t) ≤ -450 * (b ^ 2 - a ^ 2) := by
  have h := intervalIntegral.integral_mono_on order intg
    ((continuous_const.mul continuous_id).intervalIntegrable a b) bound
  change (∫ u in a..b, V u) ≤ (∫ u in a..b, (-900 : ℝ) * u) at h
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  linarith only [h]

/-- The operating ledger and the fuel-only failure can be tested on the
same admissible history after its moments and magnetic square are supplied. -/
theorem performance_and_fuel_virial {V : NNReal} {m : ProtectedPulsePerformance.Measurements}
    (pulse : ProtectedPulsePerformance.PhysicalInputs V m) {mean exterior fieldSq μ : ℝ}
    (pressure : mean - exterior ≤ 1 - 0.955 * 516) (perm : 1.256e-6 ≤ μ)
    (flux : fieldSq ≤ 0.001 ^ 2) :
    FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V)
      (ProtectedPulsePerformance.history m) ∧
      3 * (mean - exterior) + fieldSq / (2 * μ) < -1470 :=
  ⟨ProtectedPulsePerformance.performance pulse, negative_gate_virial pressure perm flux⟩

/-- The initially matched fuel loses pressure already in its right derivative.
This test uses only derivatives at launch and works at every fixed finite size
where the stated smooth preparation and its protecting collar exist. -/
theorem ignition_at_fixed_size {pressure magnetic : ℝ → ℝ} {rate : ℝ}
    (pzero : pressure 0 = 0) (mzero : magnetic 0 = 0)
    (dp : HasDerivWithinAt pressure rate (Ici 0) 0)
    (dm : HasDerivWithinAt magnetic 0 (Ici 0) 0)
    (loss : 3 * rate ≤ -0.955 * 5e19 * 0.0105 * 15.9984 * 1.602176634e-16) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 3 * pressure t + magnetic t < -1280 * t := by
  have h := IgnitionForceBalance.positive_linear_gap
    (F := fun t => -(3 * pressure t + magnetic t)) (by simp [pzero, mzero])
    (((dp.const_mul 3).add dm).neg) (show 1280 < -(3 * rate + 0) by linarith only [loss])
  filter_upwards [h] with t ht
  linarith only [ht]

/-- Causal isolation by the chosen buffer sets a size requirement on this
construction. The minor length is in metres and the pulse duration in seconds. -/
theorem causal_length {minorLength : ℝ} (buffer : 299792458 * 1.5 < 0.002 * minorLength) :
    224844343500 < minorLength := by linarith only [buffer]

/-- Average prompt heating required at ignition if the only new thermal
trace comes from adding kinetic energy to particles. Values are per accepted
reaction in keV, and the comparison alpha energy is 3500 keV. -/
theorem necessary_prompt_heat {debit credit heat : ℝ} (removed : 15.9984 < debit)
    (offset : debit ≤ credit) (kinetic : credit ≤ 2 * heat) :
    7.9992 < heat ∧ 0.00228 < heat / 3500 := by
  constructor <;> linarith only [removed, offset, kinetic]

/-- Bounded heating per existing fast alpha gives no thermal pressure
credit at the initially ash-free instant. -/
theorem initial_ash_credit {credit cap stock : ℝ} (positive : 0 ≤ credit)
    (bounded : credit ≤ cap * stock) (empty : stock = 0) : credit = 0 := by
  rw [empty, mul_zero] at bounded
  exact le_antisymm bounded positive

/-- Any nonzero allowance for the magnitude of this global force moment
is a measured pressure tolerance, with a corresponding upper operating time. -/
theorem duration_of_virial_tolerance {t virial tolerance : ℝ}
    (measured : virial < -900 * t) (accepted : |virial| ≤ tolerance) :
    t < tolerance / 900 := by
  linarith only [measured, (abs_le.mp accepted).1]

/-- The divergence of the position coordinate times a spatial stress row.
The derivatives on both sides are the actual Fréchet derivatives. -/
theorem position_stress_divergence (row : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) (smooth : DifferentiableAt ℝ row x) :
    (∑ i : Fin 3, fderiv ℝ (fun y : Fin 3 → ℝ => y j • row y) x (Pi.single i 1) i) =
      row x j + x j * ∑ i : Fin 3, fderiv ℝ row x (Pi.single i 1) i := by
  classical
  have hf := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) j x).smul
    smooth.hasFDerivAt
  change HasFDerivAt (fun y : Fin 3 → ℝ => y j • row y) _ x at hf
  rw [hf.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have basis : (∑ i : Fin 3, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j * row x i) = row x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [basis, add_comm]

/-- Testing one solenoidal stress row with any position coordinate shows that
its corresponding component has zero volume integral. Zero normal traction on
the planes bounding the enclosing box suffices for an extended stress. -/
theorem stress_component_integral_zero (a b : Fin 3 → ℝ) (order : a ≤ b)
    (row : (Fin 3 → ℝ) → Fin 3 → ℝ) (j : Fin 3) (smooth : Differentiable ℝ row)
    (solenoidal : ∀ x ∈ Icc a b, ∑ i : Fin 3, fderiv ℝ row x (Pi.single i 1) i = 0)
    (traction : ∀ (x : Fin 3 → ℝ) (i : Fin 3), x i = a i ∨ x i = b i → row x i = 0) :
    (∫ x in Icc a b, row x j) = 0 := by
  let F := fun x : Fin 3 → ℝ => x j • row x
  have dF : Differentiable ℝ F :=
    (differentiable_apply j).smul smooth
  have agree : (fun x => ∑ i : Fin 3, fderiv ℝ F x (Pi.single i 1) i)
      =ᵐ[volume.restrict (Icc a b)] (fun x => row x j) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    apply Filter.Eventually.of_forall
    intro x hx
    simpa [F, solenoidal x hx] using position_stress_divergence row j x (smooth x)
  have integrable : IntegrableOn (fun x => row x j) (Icc a b) :=
    ((continuous_apply j).comp smooth.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have div := integral_divergence_of_hasFDerivAt_off_countable a b order F (fderiv ℝ F) ∅
    Set.countable_empty dF.continuous.continuousOn
    (fun x _ => (dF x).hasFDerivAt) (integrable.congr agree.symm)
  have hi (i : Fin 3) (y : Fin 2 → ℝ) : F (i.insertNth (b i) y) i = 0 := by
    have hz := traction (i.insertNth (b i) y) i (Or.inr (by simp))
    simp [F, hz]
  have lo (i : Fin 3) (y : Fin 2 → ℝ) : F (i.insertNth (a i) y) i = 0 := by
    have hz := traction (i.insertNth (a i) y) i (Or.inl (by simp))
    simp [F, hz]
  rw [integral_congr_ae agree] at div
  simpa only [hi, lo, integral_zero, sub_zero, Finset.sum_const_zero] using div

/-- Spatial virial for a differentiable, zero-extended stress on an enclosing
three-dimensional box. Every row is solenoidal; the volume trace vanishes. -/
theorem stress_trace_integral_zero (a b : Fin 3 → ℝ) (order : a ≤ b)
    (stress : Fin 3 → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (smooth : ∀ j, Differentiable ℝ (stress j))
    (solenoidal : ∀ j x, x ∈ Icc a b →
      ∑ i : Fin 3, fderiv ℝ (stress j) x (Pi.single i 1) i = 0)
    (extended : ∀ j x, x ∉ (Set.pi univ fun i => Ioo (a i) (b i)) → stress j x = 0) :
    (∫ x in Icc a b, ∑ j : Fin 3, stress j x j) = 0 := by
  have integ (j : Fin 3) : IntegrableOn (fun x => stress j x j) (Icc a b) :=
    ((continuous_apply j).comp (smooth j).continuous).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [integral_finsetSum _ (fun j _ => integ j)]
  apply Finset.sum_eq_zero
  intro j _
  apply stress_component_integral_zero a b order (stress j) j (smooth j) (solenoidal j)
  intro x i face
  have outside : x ∉ (Set.pi univ fun k => Ioo (a k) (b k)) := by
    intro inside
    have interval := inside i (mem_univ i)
    rcases face with h | h
    · exact (ne_of_gt interval.1) h
    · exact (ne_of_lt interval.2) h
  rw [extended j x outside]
  rfl

/-- Feed the measured integral of the extended stress difference to the
same-equilibrium finite-pulse design contract. Matching the actual history
forces a negative trace integral on this cut. -/
theorem no_robust_reacting_arc {D Θ E : Type*} {V : NNReal} (c : Bridge.DesignContracts D Θ E)
    (kinetics : D → Θ → E → PulseKinetics 1.5)
    (realizes : D → Θ → E → PulseHistory 1.5 → Prop)
    (design : D) (U : Set Θ) {θ : Θ} (member : θ ∈ U)
    (a b : Fin 3 → ℝ) (order : a ≤ b) (stress : E → Fin 3 → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (smooth : ∀ e j, Differentiable ℝ (stress e j))
    (equilibrium : ∀ e, c.equilibrium design θ e → ∀ j x, x ∈ Icc a b →
      ∑ i : Fin 3, fderiv ℝ (stress e j) x (Pi.single i 1) i = 0)
    (extended : ∀ e j x, x ∉ (Set.pi univ fun i => Ioo (a i) (b i)) → stress e j x = 0)
    (measured : ∀ e h, realizes design θ e h →
      (∫ x in Icc a b, ∑ j : Fin 3, stress e j x j) < 0) :
    ¬ Bridge.RobustDesign (c.withFinitePulse (fun _ _ =>
      ProtectedPulsePerformance.operatingPoint V) kinetics realizes) design U := by
  intro robust
  obtain ⟨e, h, he, _, same, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c
      (fun _ _ => ProtectedPulsePerformance.operatingPoint V) kinetics realizes design U).mp
        robust θ member
  exact (measured e h same).ne
    (stress_trace_integral_zero a b order (stress e) (smooth e) (equilibrium e he) (extended e))

end PlasmaLean.Design.ReactingTraceArc
