/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabTerms

/-! # Spatial support and Fubini for the physical kinetic test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}


def amount (t R : ℝ) (D : Set Space) (f : Slots ℝ) :=
  ∑ i, ∫ y, f i y ∂phaseMeasure t R D

def slice (f : Slots ℝ) (x : ℝ × Space) :=
  ∑ i, ∫ p, f i (WithLp.toLp 2 x,p)

theorem iterated {f : Slots ℝ} (c : IsCompact D)
    (i : ∀ j, Integrable (f j) (phaseMeasure t R D))
    (o : ∀ y : Spacetime, y.fst ∈ Ioo 0 t → ∀ j p,
      (y.snd,p) ∉ D ×ˢ closedBall (0:Space) R → f j (y,p) = 0) :
    amount t R D f = ∫ s in Ioc 0 t, ∫ x, slice f (s,x) := by
  symm
  apply section_integral c.measurableSet measurableSet_closedBall i
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  filter_upwards with x j
  filter_upwards with p
  exact o (WithLp.toLp 2 (s,x)) hs j p

variable (l : Localized t D χ j ψ) (c : IsCompact D)
include l c

theorem drift_zero {y : Spacetime} (u : y.fst ∈ Ioo 0 t) (v : y.snd ∉ D)
    (e : ℝ) (i : Fin 6) (p : Space) (U : Spacetime → Values) :
    drift masses (charges e) (Column.tensor ψ j) i U (y,p) = 0 := by
  simp only [drift,Transport.streaming,fderiv_of_notMem_tsupport ℝ (l.zero c u v i p)]
  rfl

theorem move_off (g : SpaceSlots) (e : ℝ) (U : Spacetime → Values) (h : L ≤ R)
    (y : Spacetime) (u : y.fst ∈ Ioo 0 t) (i : Fin 6) (p : Space)
    (v : (y.snd,p) ∉ D ×ˢ closedBall (0:Space) R) :
    movePart e L g U (Column.tensor ψ j) i (y,p) = 0 := by
  by_cases b : y.snd ∈ D
  · rw [movePart,crop_zero g L i (y,p) (fun q => v ⟨b,closedBall_subset_closedBall h q⟩),zero_mul]
  rw [movePart,drift_zero l c u b,mul_zero]

theorem spin_off (g : SpaceSlots) (rate : Fin 6 → ℝ → ℝ) (h : L ≤ R)
    (y : Spacetime) (u : y.fst ∈ Ioo 0 t) (i : Fin 6) (p : Space)
    (v : (y.snd,p) ∉ D ×ˢ closedBall (0:Space) R) :
    spinPart L g rate (Column.tensor ψ j) i (y,p) = 0 := by
  by_cases b : y.snd ∈ D
  · rw [spinPart,crop_zero g L i (y,p) (fun q => v ⟨b,closedBall_subset_closedBall h q⟩),zero_mul]
  have n : (fun z => Column.tensor ψ j i (y.fst,y.snd,z)) = fun _ => 0 :=
    funext fun z => image_eq_zero_of_notMem_tsupport (l.zero c u b i z)
  simp only [spinPart,test,lapWeight,n]
  simp [AngleTest.lap,AngleTest.curve,Function.comp_def]

theorem law_off (h : ∀ i y p, p ∉ closedBall (0:Space) R → Q i y p = 0)
    (y : Spacetime) (u : y.fst ∈ Ioo 0 t) (i : Fin 6) (p : Space)
    (v : (y.snd,p) ∉ D ×ˢ closedBall (0:Space) R) :
    lawPart Q (Column.tensor ψ j) i (y,p) = 0 := by
  by_cases b : y.snd ∈ D
  · exact mul_eq_zero_of_left (h i y p (fun w => v ⟨b,w⟩)) _
  rw [lawPart,test]
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (l.zero c u b i p))

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
