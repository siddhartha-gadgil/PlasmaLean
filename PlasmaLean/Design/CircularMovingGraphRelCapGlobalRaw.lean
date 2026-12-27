/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapGlobal

/-! # The unrestricted spatial law in the weak limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample


open FieldData


variable {A S L M F : ℝ} {d : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {m q : Fin 6 → ℝ} {B : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {H : Space → Space}
    {X : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {φ : Weight}

def unrestricted (B : Calibrated) (P : Parameters) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (φ : Weight) (t : ℝ) :=
  ∫ x : Space, ∫ y, rawLaw B P (Transport.stateAt L g t x) y *
    cellTest φ (WithLp.toLp 2 (t,x)) y ∂Species.μ

variable (h : LocalDynamics (Sensors.radial _ d F hi) B P m q rate S L g G X H)
    (l : L ≤ F)

include h l

theorem LocalDynamics.raw :
    let s := Sensors.radial _ d F hi
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      let u := Transport.stateAt L g t x
      (∀ᵐ y ∂Species.μ, s.law B P u y = rawLaw B P u y) ∧
      localLoss s B P u = rawLoss B P u := by
  let s := Sensors.radial _ d F hi
  have mk : MeasurableSet (slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have e : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [patch_ae mk h.stopped S,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae e] with t u ht v
  filter_upwards [u] with x a
  have r := a ⟨ht.1,lt_of_le_of_ne ht.2 v⟩
  have j : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * Transport.stateAt L g t x y =
      Transport.stateAt L g t x y := by
    filter_upwards [r.support] with y o
    by_cases i : y.2 ∈ closedBall (0:Space) L
    · rw [mem_closedBall,dist_zero_right] at i
      rw [show s.v.χ y.2 = 1 from Rel.Transfer.Window.outer_plateau M d F _ (i.trans l),one_mul]
    rw [Transport.stateAt,o i,mul_zero]
  exact ⟨s.raw_eq B P r.box r.fuel rfl j,s.raw_loss B P r.box r.fuel rfl j⟩

theorem LocalDynamics.raw_test (a : A ∈ Icc 0 S) (φ : Weight) :
    (∫ t in (0:ℝ)..A, lawMoment (Sensors.radial _ d F hi) B P L g φ t) =
      ∫ t in (0:ℝ)..A, unrestricted B P L g φ t := by
  rw [intervalIntegral.integral_of_le a.1,intervalIntegral.integral_of_le a.1]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right a.2) le_rfl)
    (h.raw l)] with t v
  apply integral_congr_ae
  filter_upwards [v] with x w
  apply integral_congr_ae
  filter_upwards [w.1] with y i
  exact congrArg (· * _) i

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
