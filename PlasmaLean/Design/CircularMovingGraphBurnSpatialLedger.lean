/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnSpatialTransfer

/-! # Fast elimination and signed flux ledgers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

variable {a b : Layer} {g : Geometry} {h : PulseHistory 10}

private theorem positive_total {p : PulseRate 10} (pos : ∀ s ∈ I, 0 ≤ p.rate s)
    {t} (ht : t ∈ I) : 0 ≤ p.total t := by
  simpa only [PulseRate.total_const,mul_zero] using
    (PulseRate.const 10 0).total_mono p pos ht

/-- The whole-vessel balance is in particle counts. The directly deposited
power is at most 3400 keV per transfer, with 22.5 keV separately carried
by the slow ash. Both bounds integrate without a short-prefix error. -/
theorem fast_prefix (N : ℝ → ℝ) (J X D : PulseRate 10)
    (number : ∀ t ∈ I, 0 ≤ N t ∧
      N t = h.fusion.total t / Fusion.fusionEnergy - J.total t - X.total t)
    (rates : ∀ t ∈ I, 0 ≤ J.rate t ∧ 0 ≤ X.rate t ∧
      D.rate t ≤ 3400*Fusion.keV*J.rate t ∧
      (h.volume 1).alphaDep.rate t = D.rate t + 22.5*Fusion.keV*J.rate t)
    (t : ℝ) (ht : t ∈ I) :
    ∃ n j x : ℝ, 0 ≤ n ∧ 0 ≤ j ∧ 0 ≤ x ∧
      h.fusion.total t = Fusion.fusionEnergy * (n+j+x) ∧
      (h.volume 1).alphaDep.total t ≤ 3422.5*Fusion.keV*j := by
  refine ⟨N t,J.total t,X.total t,(number t ht).1,
    positive_total (fun s hs => (rates s hs).1) ht,
    positive_total (fun s hs => (rates s hs).2.1) ht,?_,?_⟩
  · have nz : Fusion.fusionEnergy ≠ 0 := by norm_num [Fusion.fusionEnergy,Fusion.keV]
    rw [(number t ht).2]
    field_simp
    ring
  · let upper : PulseRate 10 :=
      ⟨fun s => 3422.5*Fusion.keV*J.rate s,J.integrable.const_mul _⟩
    refine le_trans ((h.volume 1).alphaDep.total_mono upper ?_ ht) ?_
    · intro s hs
      rw [(rates s hs).2.2.2]
      change _ ≤ 3422.5*Fusion.keV*J.rate s
      linarith only [(rates s hs).2.2.1]
    · simp only [upper,PulseRate.total,intervalIntegral.integral_const_mul,le_refl]

/-- Subtract the measured bulk kinetic energy from the lab kinetic balance.
The electric work is signed and only the sum of all heat fluxes is needed. -/
theorem thermal_prefix (v : PulseVolume 10) (lab bulk : ℝ → ℝ)
    (flux work sink drift : PulseRate 10)
    (stored : ∀ t ∈ I, v.energy t = lab t - bulk t)
    (bulk_rate : ∀ t ∈ I, bulk t - bulk 0 = drift.total t)
    (balance : ∀ t ∈ I, lab t - lab 0 = v.aux.total t + v.alphaDep.total t -
      v.radiation.total t - sink.total t - flux.total t + work.total t)
    (partition : ∀ t ∈ I, v.otherLoss.total t + v.neoEnergy t +
        PulseSpecies.sum (fun i => (v.species i).turbulentHeat.total t) =
      sink.total t + flux.total t - work.total t + drift.total t)
    (t : ℝ) (ht : t ∈ I) :
    v.energy t = v.energy 0 + v.remainingHeat t - v.neoEnergy t := by
  rw [stored t ht,stored 0 (left_mem_Icc.mpr (by norm_num)),PulseVolume.remainingHeat]
  linarith only [bulk_rate t ht,balance t ht,partition t ht]

/-- Flux convention independent of how the outward number rate is split. -/
theorem number_prefix (v : PulseVolume 10) (i : PulseSpecies) (flux : PulseRate 10)
    (balance : ∀ t ∈ I, (v.species i).inventory t - (v.species i).inventory 0 =
      (v.species i).otherSource.total t - i.burned (v.fusion.total t) - flux.total t)
    (partition : ∀ t ∈ I, (v.species i).outwardRate t = flux.rate t)
    (fuel : ∀ t ∈ I, (v.species i).fueling.rate t = 0)
    (t : ℝ) (ht : t ∈ I) :
    (v.species i).inventory t = (v.species i).inventory 0 + v.remainingParticles i t -
      (v.species i).neoParticles.total t := by
  have z : (v.species i).fueling.total t = 0 := by
    have e := (v.species i).fueling.total_mono (.const 10 0) (fun s hs => (fuel s hs).le) ht
    rw [PulseRate.total_const,mul_zero] at e
    exact le_antisymm e (positive_total (fun s hs => (fuel s hs).ge) ht)
  have f : (v.species i).neoParticles.total t + (v.species i).otherParticles.total t =
      flux.total t := by
    unfold PulseRate.total
    rw [← intervalIntegral.integral_add ((v.species i).neoParticles.intervalIntegrable_prefix ht)
      ((v.species i).otherParticles.intervalIntegrable_prefix ht)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => partition s (Icc_subset_Icc_right ht.2 hs)
  simp only [PulseVolume.remainingParticles,z]
  linarith only [f,balance t ht]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
