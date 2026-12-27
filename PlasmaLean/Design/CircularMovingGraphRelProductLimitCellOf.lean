/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCeiling

/-! # Zero extension of physical cells on one fixed momentum ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {P : Parameters} {s : Sensors} {R : ℝ} {f : Fin 6 → Space → ℝ}

/-- The two ceilings for momentum densities specified only on a ball. -/
structure OnBall (P : Parameters) (s : Sensors) (R : ℝ) (f : Fin 6 → Space → ℝ) : Prop where
  meas : ∀ i, Measurable (f i)
  box : ∀ i, ∀ᵐ p ∂Average.ν R, f i p ∈ Icc 0 s.v.M
  fuel : ∀ i ∈ fuels, ∀ᵐ p ∂Average.ν R, f i p ∈ Icc 0 P.A

/-- Extend by zero outside the fixed momentum ball. The fallback zero
cell is unused for any of the densities with physical bounds. -/
def cellOf (R : ℝ) (f : Fin 6 → Space → ℝ) : Mild.Cell := by
  classical
  exact if h : Integrable (crop R (Function.uncurry f)) μ then h.toL1 _ else 0

namespace OnBall

variable (h : OnBall P s R f)

include h

/-- The cut extension is integrable on the entire six-species phase fiber. -/
theorem integrable : Integrable (crop R (Function.uncurry f)) μ := by
  have m : MeasurableSet (allSlots R) := MeasurableSet.univ.prod measurableSet_closedBall
  have j : Measurable (Function.uncurry f) := measurable_from_prod_countable_right h.meas
  have i : Integrable ((allSlots R).indicator (fun _ => s.v.M)) μ :=
    (integrable_indicator_iff m).mpr (integrableOn_const (allSlots_finite R))
  refine i.mono' (j.indicator m).aestronglyMeasurable (all_species_ae fun a => ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp (h.box a)] with p d
  by_cases w : p ∈ closedBall (0:Space) R
  · have k : (a,p) ∈ allSlots R := ⟨mem_univ _,w⟩
    simp only [crop,indicator_of_mem k,Function.uncurry_apply_pair,
      Real.norm_of_nonneg (d w).1]
    exact (d w).2
  · have k : (a,p) ∉ allSlots R := fun z => w z.2
    simp only [crop,indicator_of_notMem k,norm_zero,le_refl]

/-- The L¹ cell is represented by its zero extension. -/
theorem cell : ⇑(cellOf R f) =ᵐ[μ] crop R (Function.uncurry f) := by
  rw [cellOf,dite_eq_left h.integrable]
  exact h.integrable.coeFn_toL1

/-- Restriction of the canonical cell recovers the original density. -/
theorem slot (i : Fin 6) : (fun p => cellOf R f (i,p)) =ᵐ[Average.ν R] f i := by
  filter_upwards [ae_restrict_of_ae (species_ae h.cell i),
    ae_restrict_mem measurableSet_closedBall] with p g l
  rw [g,crop,indicator_of_mem (show (i,p) ∈ allSlots R from ⟨mem_univ _,l⟩)]
  rfl

/-- Each individual slot retains every nonnegative specified ceiling. -/
theorem ceiling (i : Fin 6) {M : ℝ} (m : 0 ≤ M)
    (a : ∀ᵐ p ∂Average.ν R, f i p ∈ Icc 0 M) :
    ∀ᵐ p, cellOf R f (i,p) ∈ Icc 0 M := by
  filter_upwards [species_ae h.cell i,
    (ae_restrict_iff' measurableSet_closedBall).mp a] with p e b
  rw [e,crop]
  by_cases l : p ∈ closedBall (0:Space) R
  · rw [indicator_of_mem (show (i,p) ∈ allSlots R from ⟨mem_univ _,l⟩)]
    exact b l
  · rw [indicator_of_notMem (show (i,p) ∉ allSlots R from fun y => l y.2)]
    exact ⟨le_rfl,m⟩

/-- All three physical hypotheses hold for the same zero extension. -/
theorem stopped : StoppedCell P s R (cellOf R f) := by
  refine ⟨all_species_ae fun i => h.ceiling i s.v.mp (h.box i),?_,?_⟩
  · apply all_species_ae
    intro i
    by_cases d : i ∈ fuels
    · exact (h.ceiling i P.hA (h.fuel i d)).mono fun _ e _ => e
    exact ae_of_all _ fun _ k => (d k).elim
  filter_upwards [h.cell] with y e l
  rw [e,crop,indicator_of_notMem (show y ∉ allSlots R from fun a => l a.2)]

end OnBall

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
