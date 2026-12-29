/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyComponent
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEnergy

/-! # A bounded energy increment on all controlled families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

variable {δ : Ω → ℝ}

theorem word_increment (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (d : ∀ o, |δ o| = h o^2)
    (l : w.length ≤ 8) :
    Bounded (fun o => ∑ i,
      (pieceEnergy ν (step A h δ u) w i o - pieceEnergy ν u w i o)/δ o) := by
  have b := Bounded.sum Finset.univ (F:=fun i o =>
    (pieceEnergy ν (step A h δ u) w i o - pieceEnergy ν u w i o)/δ o -
      2 * work A ν h u w i o) fun i _ => component_increment s c p q d l i
  refine Eq.mp (congrArg Bounded ?_) (b.add (work_bound s c p l))
  funext o
  rw [Pi.add_apply,Finset.sum_sub_distrib,sub_add_cancel]

theorem energy_parts (ν : ι → (ι → ℝ) → ℝ) (u : Ω → Profile ι) (o : Ω) :
    energy ν (u o) = ∑ w ∈ words 8, ∑ i, pieceEnergy ν u w i o := by
  simp only [energy,pieceEnergy,cross,metric,sq,mul_assoc]
  rfl

theorem Symmetric.increment (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (d : ∀ o, |δ o| = h o^2) :
    Bounded (fun o => (energy ν (u o + δ o • rhs A (h o) (u o)) - energy ν (u o))/δ o) := by
  have b := Bounded.sum (words 8) (F:=fun w o => ∑ i,
    (pieceEnergy ν (step A h δ u) w i o - pieceEnergy ν u w i o)/δ o)
    fun _ hw => word_increment s c p q d (mem_words.mp hw)
  refine Eq.mp (congrArg Bounded ?_) b
  funext o
  change _ = (energy ν (step A h δ u o) - energy ν (u o))/δ o
  rw [energy_parts ν (step A h δ u),energy_parts ν u]
  simp_rw [←Finset.sum_div,Finset.sum_sub_distrib]


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
