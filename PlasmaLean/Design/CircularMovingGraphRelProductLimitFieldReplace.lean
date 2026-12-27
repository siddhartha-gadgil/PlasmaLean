/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldOverlap

/-! # Replacing local Maxwell extensions by a common field in the weak equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

namespace FieldData

variable {A S L r t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}
    {s : Sensors} {B : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {H : Space → Space} {φ : Weight} {G : Species.Phase → ℝ}

open Transport

/-- The streaming integral in one physical field over the whole space. -/
def streamField (m q : Fin 6 → ℝ) (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (φ : Weight) (U : ℝ → Space → MaxwellGroup.Fiber) (H : Space → Space) :=
  ∫ t in (0:ℝ)..A, ∫ x, integralTest
    (Transport.streaming m q φ t x (U t x,H x)) (stateAt L g t x)

def terminalField (s : Sensors) (B : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (G : Species.Phase → ℝ)
    (U : ℝ → Space → MaxwellGroup.Fiber) (H : Space → Space) (φ : Weight) :=
  initialMoment φ G +
    ((∫ t in (0:ℝ)..A, lawMoment s B P L g φ t) + angularLimit A L g φ rate) +
    streamField m q A L g φ U H

/-- Equality of the fields on the observation ball throughout the prefix
makes the whole-space streaming test equal to the localized one. -/
theorem stream_eq (ha : 0 ≤ A) (l : Windowed φ b r)
    {U : ℝ → Space → MaxwellGroup.Fiber}
    (e : ∀ t ∈ Icc 0 A, ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = U t x) :
    streamLimit m q A L g φ b r V J H = streamField m q A L g φ U H := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  unfold Transport.tested
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [e t ht] with x eq
  by_cases i : x ∈ ball b r
  · rw [indicator_of_mem i,Transport.pair,eq i]
  rw [indicator_of_notMem i]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards with y
  simp [Transport.streaming,l _ _ _ _ i]

/-- Each local extension agrees with the solution of the globally driven
Maxwell equation on the whole observation ball. -/
theorem fixed (d : FieldData m q A L g (⇑V') b r V J)
    (a : A ∈ Ioo 0 S) (j : IntegrableOn J' (Ioc 0 S))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J' t) =ᵐ[volume] sourceMoment m q L g t)
    (ht : t ∈ Icc 0 A) :
    ∀ᵐ x, x ∈ ball b r →
      forced V (fun s => -J s) t x = forced V' (fun s => -J' s) t x := by
  have z : Ioc 0 A ⊆ Ioc 0 S := Ioc_subset_Ioc_right a.2.le
  apply d.replace ht (j.mono_set z) (ae_of_all _ fun _ _ => rfl)
  filter_upwards [ae_mono (Measure.restrict_mono z le_rfl) h] with t e
  exact e.mono fun _ l _ => l

theorem terminal_eq (ha : 0 ≤ A) (l : Windowed φ b r)
    {U : ℝ → Space → MaxwellGroup.Fiber}
    (e : ∀ t ∈ Icc 0 A, ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = U t x) :
    terminal s B P m q rate A L g G b r V J H φ =
      terminalField s B P m q rate A L g G U H φ := by
  unfold terminal terminalField
  rw [stream_eq ha l e]

end FieldData

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
