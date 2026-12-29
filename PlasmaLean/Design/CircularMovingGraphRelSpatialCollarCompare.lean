/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRun
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseField

/-! # A comparison of local energy budgets on a common exceptional set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

namespace CollarEnergy


/-- The terminal energy and the total removal rate are integrated separately.
This avoids choosing common representatives at uncountably many times. -/
structure Ledger (E D : ℝ → Space → ℝ) : Prop where
  energy : ∀ t, Integrable (E t)
  losses : ∀ t, Integrable (D t)
  time : IntervalIntegrable (fun s => ∫ z, D s z) volume 0 10
  total : ∀ t ∈ Icc (0:ℝ) 10,
    (∫ z, E t z) + (∫ s in (0:ℝ)..t, ∫ z, D s z) = ∫ z, E 0 z

variable {U : Set Space} {K : ℝ}

/-- A change supported on a set can be computed by subtraction on that set. -/
theorem local_difference {f g : Space → ℝ} (hu : MeasurableSet U)
    (i : Integrable f) (j : Integrable g) (agree : ∀ᵐ z ∂volume, z ∉ U → f z = g z) :
    (∫ z, f z) - (∫ z, g z) = (∫ z in U, f z) - (∫ z in U, g z) := by
  rw [← integral_sub i j, ← integral_sub i.integrableOn j.integrableOn,
    ← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards [agree] with z hz
  by_cases h : z ∈ U
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hz h,sub_self]

variable {E D F G : ℝ → Space → ℝ}

/-- A single bounded reference suffices. All constants can be fixed before
the second scattering law, including its phase support. -/
theorem compare (a : Ledger E D) (b : Ledger F G) (hu : MeasurableSet U)
    (fin : volume U ≠ ⊤)
    (initial : (∫ z, E 0 z) ≤ ∫ z, F 0 z)
    (terminal : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume, z ∉ U → E t z = F t z)
    (agree : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume, z ∉ U → G t z = D t z)
    (upper : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume, G t z - D t z ≤ K)
    (pk : 0 ≤ K) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z in U, E t z) ≤ (∫ z in U, F t z) + 10 * K * volume.real U := by
  have le (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ z, G s z) - (∫ z, D s z) ≤ K * volume.real U := by
    have k : s ∈ Icc (0:ℝ) 10 := ⟨hs.1,hs.2.trans ht.2⟩
    rw [local_difference hu (b.losses s) (a.losses s) (agree s k),
      ← integral_sub (b.losses s).integrableOn (a.losses s).integrableOn]
    have h := integral_mono_ae
      ((b.losses s).integrableOn.sub (a.losses s).integrableOn)
      (integrableOn_const (C:=K) fin) (ae_restrict_of_ae (upper s k))
    simpa only [setIntegral_const,smul_eq_mul,mul_comm,Pi.sub_apply] using h
  have j : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) 10 := by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc_right ht.2
  have i := b.time.mono_set j
  have l := a.time.mono_set j
  have p := intervalIntegral.integral_mono_on ht.1 (i.sub l) intervalIntegrable_const le
  rw [intervalIntegral.integral_sub i l,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul] at p
  have q := p.trans (mul_le_mul_of_nonneg_right ht.2
    (mul_nonneg pk (measureReal_nonneg (μ:=volume) (s:=U))))
  rw [← sub_le_iff_le_add', ← local_difference hu (a.energy t) (b.energy t) (terminal t ht)]
  linarith only [initial,a.total t ht,b.total t ht,q]

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
