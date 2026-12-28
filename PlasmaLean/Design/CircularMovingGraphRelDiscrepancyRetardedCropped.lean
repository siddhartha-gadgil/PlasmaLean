/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedSheet
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionSample

/-! # Native cell representatives on the physical momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
abbrev SpaceSlots := Fin 6 → Spacetime → Space → ℝ

variable {S L C : ℝ} {g : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}

def cropped (L : ℝ) (g : SpaceSlots) : SpaceSlots :=
  fun i x => (closedBall (0:Space) L).indicator (g i x)

theorem cropped_slot (b : ∀ i, LimitBox C (g i)) (L : ℝ) (x : Spacetime) (i : Fin 6) :
    (fun p => cellsOf L g x (i,p)) =ᵐ[volume] cropped L g i x := by
  have h : Kinetic.PhaseBox C (fun i _ => g i x) := fun i =>
    ⟨(b i).1.of_uncurry_left.comp measurable_snd,fun _ => (b i).2 x⟩
  exact Change.density_slot h i L 0

theorem cropped_limit (L : ℝ) (b : ∀ i, LimitBox C (g i)) (i : Fin 6) :
    LimitBox C (cropped L g i) := by
  refine ⟨(b i).1.indicator (measurableSet_closedBall.preimage measurable_snd),?_⟩
  intro x p
  by_cases h : p ∈ closedBall (0:Space) L
  · rw [cropped,indicator_of_mem h]; exact (b i).2 x p
  rw [cropped,indicator_of_notMem h]
  have a := (b i).2 x p
  exact ⟨le_rfl,a.1.trans a.2⟩

theorem cropped_on (w : Sample τ f S L C a s P F z g) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab S), OnBall P s L (fun i => cropped L g i x) := by
  filter_upwards [w.observations.limit] with x h
  refine ⟨fun i => (cropped_limit L w.bound i).1.of_uncurry_left,?_,?_⟩
  · intro i
    filter_upwards [h.box i,ae_restrict_mem measurableSet_closedBall] with p m u
    rw [cropped,indicator_of_mem u]; exact m
  intro i e
  filter_upwards [h.fuel i e,ae_restrict_mem measurableSet_closedBall] with p m u
  rw [cropped,indicator_of_mem u]; exact m

theorem cropped_law (w : Sample τ f S L C a s P F z g) (d : Calibrated) :
    ∃ Q, Law S L s P d (cropped L g) Q :=
  law_exists (fun i => (cropped_limit L w.bound i).1) (cropped_on w) d
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
