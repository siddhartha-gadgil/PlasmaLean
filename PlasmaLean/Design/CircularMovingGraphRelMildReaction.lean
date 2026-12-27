/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm
public import PlasmaLean.Design.CircularMovingGraphRelReactionReach

/-! # Realization of the relativistic reaction as an admissible source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


open Kernel.Local.Reaction
variable (b : Parameters) (θ : Activation 1) (e : ℝ)

abbrev reaction (t : ℝ) (u : Cell) : Cell := Kernel.Local.Reaction.shifted b (Or.inl rfl) θ b.loss t u

/-- Every active collision enters two actual daughter densities and
removes both incoming particles. Only the two fuels are clipped. -/
theorem reaction_term :
    ∃ N P, Nonempty (SourceTerm (charges e) b.loss N P (reaction b θ)) := by
  obtain ⟨K,j,l,z⟩ := shifted_gain b (p := 1) (Or.inl rfl) θ b.loss
  obtain ⟨N,g,h⟩ := shifted_box b
  obtain ⟨P,p⟩ := shifted_reach b (p := 1) (Or.inl rfl) θ b.loss
  refine ⟨N,P,⟨K,j,l,z,b.nonneg.2.2.1,g,?_,?_,
    shifted_charged b (Or.inl rfl) θ b.loss e,p⟩⟩
  · intro t M u a
    exact h (Or.inl rfl) θ le_rfl t a
  intro t u
  apply all_species_ae
  intro i
  by_cases a : i ∈ fuels
  · exact (shifted_fuels b (Or.inl rfl) θ b.loss t u i a).mono (fun _ e _ => e)
  exact ae_of_all _ (fun _ k => (a k).elim)

theorem physical_fuels {M : ℝ} {u : Cell} (a : Ceiling fuels M u) (d : M ≤ b.A) :
    Fuels b u := by
  intro i hi
  have s := species_ae a i
  filter_upwards [ae_restrict_of_ae s] with x g
  exact ⟨(g hi).1,(g hi).2.trans d⟩

theorem reaction_exact {M : ℝ} {u : Cell} (a : Ceiling fuels M u) (d : M ≤ b.A) (t : ℝ) :
    ⇑(reaction b θ t u) =ᵐ[Species.μ] fun y => b.loss * u y +
      θ.value t u * Kernel.Local.Reaction.physical b (fun x => u (0,x)) (fun x => u (1,x)) y :=
  (physical_fuels b a d).shifted (Or.inl rfl) θ b.loss t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
