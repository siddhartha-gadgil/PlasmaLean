/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.FinitePulse
import Mathlib.Tactic

/-!
# First-passage certificates for a finite thermal pulse

An absorbing crossing of each observation surface is used only to track tagged
cohorts. The physical surface may let particles return. Time-dependent
subprobability matrices describe paths that have survived an entire step.
The finite recurrence charges every crossing inside that step. Verified
one-step residuals, weighted by survival, propagate to every initial bin.
Independent tags for particle inventory and thermal-energy stock then feed
the existing signed balance on each physical cut.
-/

public section
noncomputable section

namespace PlasmaLean.Design.FinitePulseFirstPassage

open Contract Set MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Exact or bounding backward first-hit recurrence, counting crossings within
the time step before transferring the surviving population. The accumulated
error propagates only down surviving rows. Rowwise upper residuals may differ. -/
theorem backward_hit_bound (hit estimate error charge : ℕ → ι → ℝ)
    (immediate : ℕ → ι → ℝ) (survive : ℕ → ι → ι → ℝ)
    (positive : ∀ k i j, 0 ≤ survive k i j)
    (initial : ∀ i, hit 0 i ≤ estimate 0 i + error 0 i)
    (physical : ∀ k i, hit (k + 1) i ≤
      immediate k i + ∑ j, survive k i j * hit k j)
    (upper : ∀ k i, immediate k i + ∑ j, survive k i j * estimate k j ≤
      estimate (k + 1) i + charge k i)
    (accumulate : ∀ k i, charge k i + ∑ j, survive k i j * error k j ≤ error (k + 1) i) :
    ∀ k i, hit k i ≤ estimate k i + error k i := by
  intro k
  induction k with
  | zero => exact initial
  | succ k ih =>
    intro i
    have cmp := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_left (ih j) (positive k i j))
    simp_rw [mul_add, Finset.sum_add_distrib] at cmp
    linarith only [cmp, physical k i, upper k i, accumulate k i]

/-- A row-survival cap below one gives a geometric, finite-horizon error
allowance even if the candidate backward estimate has a uniform step defect. -/
theorem uniform_residual {i : ι} (survive : ι → ι → ℝ) {p δ e e' : ℝ}
    (mass : ∑ j, survive i j ≤ p) (nonneg : 0 ≤ e) (step : δ + p * e ≤ e') :
    δ + ∑ j, survive i j * e ≤ e' := by
  rw [← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right mass nonneg, step]

/-- For conservative paths, the decrease of an internal inventory equals
first hits of initially enclosed tags minus returned tags and initially
external arrivals. This applies also to a conserved energy-weighted measure. -/
theorem signed_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {initial atTime hit : Set Ω} (h₀ : MeasurableSet initial) (ht : MeasurableSet atTime)
    (origin : hit ⊆ initial) (crossing : initial \ atTime ⊆ hit) :
    μ.real initial - μ.real atTime =
      μ.real hit - μ.real (hit ∩ atTime) - μ.real (atTime \ initial) := by
  have gone : initial \ atTime = hit \ atTime := by
    ext x
    exact ⟨fun hx => ⟨crossing hx, hx.2⟩, fun hx => ⟨origin hx.1, hx.2⟩⟩
  have a := measureReal_inter_add_sdiff (μ := μ) (s := initial) ht
  have b := measureReal_inter_add_sdiff (μ := μ) (s := atTime) h₀
  have c := measureReal_inter_add_sdiff (μ := μ) (s := hit) ht
  rw [gone] at a
  rw [inter_comm] at b
  linarith

/-- A tag can lose energy without crossing. Subtract a separately measured
debit, then integrate the crossing-energy bound against the birth law. -/
theorem weighted_stock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {hit : Set Ω} (meas : MeasurableSet hit) (w cost available : Ω → ℝ)
    (iw : Integrable w μ) (ic : Integrable cost μ) (ia : Integrable available μ)
    (physical : ∀ᵐ x ∂μ, w x - hit.indicator w x - cost x ≤ available x) :
    (∫ x, w x ∂μ) - (∫ x in hit, w x ∂μ) - (∫ x, cost x ∂μ) ≤ ∫ x, available x ∂μ := by
  have cmp := integral_mono_ae ((iw.sub (iw.indicator meas)).sub ic) ia physical
  have a := integral_sub (iw.sub (iw.indicator meas)) ic
  have b := integral_sub iw (iw.indicator meas)
  simp only [Pi.sub_apply] at a b cmp
  rwa [a, b, integral_indicator meas] at cmp

/-- Number or thermal-energy weights belong to the selected birth cohorts.
The physical reading or rigorous lower bound must account for work, removed
fuel, and membership in the measured thermal population over the prefix. -/
structure TaggedCut (ι : Type*) [Fintype ι] (floor observed : ℝ) where
  weight : ι → ℝ
  hit : ι → ℝ
  upper : ι → ℝ
  debit : ℝ
  positive : ∀ i, 0 ≤ weight i
  checked : ∀ i, hit i ≤ upper i
  surviving : (∑ i, weight i * (1 - hit i)) - debit ≤ observed
  allowance : floor ≤ (∑ i, weight i * (1 - upper i)) - debit

/-- A first-passage weighted reserve retains a measured prefix floor. -/
theorem TaggedCut.floor_le {floor observed : ℝ} (c : TaggedCut ι floor observed) :
    floor ≤ observed := by
  have cmp := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (c.checked i) 1) (c.positive i))
  linarith only [cmp, c.surviving, c.allowance]

/-- Per-prefix first-passage reserves for each physical inventory and the
thermal energy, together with the actual balance laws, yield operational C2. -/
theorem transport {s : PulseSpec} {h : PulseHistory s.duration}
    (energy : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
      (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
        (h.volume r).neoEnergy t)
    (particles : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
      let p := (h.volume r).species i
      p.inventory t = p.inventory 0 + (h.volume r).remainingParticles i t -
        p.neoParticles.total t)
    (thermal : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
      TaggedCut ι (s.energyFloor r t : ℝ) ((h.volume r).energy t))
    (counts : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
      TaggedCut ι (s.inventoryFloor i r t : ℝ) (((h.volume r).species i).inventory t)) :
    FinitePulseTransport s h :=
  FinitePulseTransport.of_profile_floors energy particles
    (fun r hr t ht => (thermal r hr t ht).floor_le)
    (fun r hr t ht i => (counts r hr t ht i).floor_le)

/-- A normalized fuel cohort has this sufficient extra first-exit reserve
when the same cohort's separate burn debit is at most 13.5%. -/
theorem protected_fuel_slack {burn firstExit : ℝ} (b : burn ≤ 0.135)
    (f : firstExit ≤ 0.005) : 0.86 ≤ 1 - burn - firstExit := by linarith

/-- Convert a certified exponential first-passage estimate in a one-sided
diffusion comparison to a physical gap-duration criterion. The diffusion
comparison on the actual orbit model is an independent hypothesis. -/
theorem diffusion_allowance {p D T gap ε : ℝ} (dpos : 0 < D) (time : 0 < T) (eps : 0 < ε)
    (tail : p ≤ Real.exp (-(gap ^ 2) / (4 * D * T)))
    (room : 4 * D * T * (-Real.log ε) ≤ gap ^ 2) : p ≤ ε := by
  calc
    p ≤ Real.exp (-(gap ^ 2) / (4 * D * T)) := tail
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr
      ((div_le_iff₀ (show 0 < 4 * D * T by positivity)).mpr (by linarith only [room]))
    _ = ε := Real.exp_log eps

end PlasmaLean.Design.FinitePulseFirstPassage
