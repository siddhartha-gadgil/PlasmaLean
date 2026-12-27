/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairing

/-! # Passage to the limit for the full transport moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

theorem streaming_limit (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (ha : A ∈ Ioo 0 S) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (j : Test φ) (win : Windowed φ 0 b)
    (i : StrictMono ι) (a : ∀ᵐ x ∂tube A b,
      Tendsto (fun n => observation D H (z (ι n)) x) atTop (𝓝 (X x,Y x)))
    (h : Controlled D H A b) :
    Integrable (reading m q φ X Y (density L g)) (strip A) ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..A,
      Pulse.moment (Pulse.stream m q (D (z (ι n))) (H (z (ι n))) φ) t (f (z (ι n)) t))
      atTop (𝓝 (∫ x, reading m q φ X Y (density L g) x ∂strip A)) := by
  obtain ⟨j₁,j₂,l⟩ := read_limit w ha.2 pm d j i a q h
  obtain ⟨p,r⟩ := read_strip win _ j₁
  refine ⟨p,?_⟩
  rw [← r]
  have e : ∀ᶠ n in atTop, A < τ (z (ι n)) := by
    obtain ⟨v,g,h⟩ := exists_between ha.2
    exact ((w.mono.comp i).tendsto_atTop.eventually (w.reach v h)).mono fun _ l => g.trans_le l
  apply l.congr'
  filter_upwards [e,j₂] with n hn i
  rw [intervalIntegral.integral_of_le ha.1.le,tube,integral_prod _ i]
  apply integral_congr_ae
  filter_upwards [slices w ha.2 0 b] with t ht
  rw [pairing_stream pm q d j win]
  apply integral_congr_ae
  filter_upwards [ht.2 _ hn] with x hx
  simp only [successive,reading,slicesAt,hx,add_zero]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
