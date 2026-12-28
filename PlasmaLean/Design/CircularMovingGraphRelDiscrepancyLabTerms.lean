/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLab

/-! # The three integrable parts of a physical kinetic test -/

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


def movePart (e L : ℝ) (g : SpaceSlots) (U : Spacetime → Values) (φ : Weight) : Slots ℝ :=
  fun i y => slots (cropped L g) i y * drift masses (charges e) φ i U y

def spinPart (L : ℝ) (g : SpaceSlots) (rate : Fin 6 → ℝ → ℝ) (φ : Weight) : Slots ℝ :=
  fun i y => slots (cropped L g) i y * test (lapWeight rate φ) i y

def lawPart (Q : SpaceSlots) (φ : Weight) : Slots ℝ :=
  fun i y => slots Q i y * test φ i y

def forcePart (e L : ℝ) (g : SpaceSlots) (U : Spacetime → Values) :=
  kicks masses (charges e) (Transport.electric ∘ U) (Transport.magnetic ∘ U) (slots (cropped L g))

theorem parts (e L : ℝ) (g Q : SpaceSlots) (rate : Fin 6 → ℝ → ℝ)
    (U : Spacetime → Values) (φ : Weight) (i : Fin 6) (y : XP) :
    equation masses rate (slots (cropped L g)) (slots Q) (forcePart e L g U) φ i y =
      movePart e L g U φ i y + spinPart L g rate φ i y + lawPart Q φ i y := by
  let v := Average.V (masses i) y.2
  let a := charges e i • (readE (U y.1).1 + cross v (readB (U y.1).1 + (U y.1).2))
  let f := slots (cropped L g) i y
  have u : (f, f • v,forcePart e L g U i y) = f • ((1:ℝ),v,a) := by
    simp only [Prod.smul_mk,smul_eq_mul,mul_one]
    rfl
  simp only [equation,movePart,spinPart,lawPart,drift,Transport.streaming,Transport.kick_eq]
  erw [u,map_smul]
  rfl

theorem crop_bound (b : ∀ i, LimitBox C (g i)) (L : ℝ) (i : Fin 6) (y : XP) :
    ‖slots (cropped L g) i y‖ ≤ C :=
  (Real.norm_of_nonneg ((cropped_limit L b i).2 y.1 y.2).1).trans_le
    ((cropped_limit L b i).2 y.1 y.2).2

theorem crop_zero (g : SpaceSlots) (L : ℝ) (i : Fin 6) (y : XP)
    (n : y.2 ∉ closedBall (0:Space) L) : slots (cropped L g) i y = 0 :=
  indicator_of_notMem n _

variable (l : Localized t D χ j ψ) (c : IsCompact D)
include l c

theorem move_int (h : ∀ i, LimitBox C (g i)) (e L R : ℝ)
    (i : Fin 6) (v : Integrable U (region t D)) :
    Integrable (movePart e L g U (Column.tensor ψ j) i) (phaseMeasure t R D) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t c
  exact (drift_int (L:=R) masses_pos (charges e) l.diff l.valid.supp i v).bdd_mul
    (cropped_limit L h i).1.aestronglyMeasurable (ae_of_all _ (crop_bound h L i))

theorem spin_int (h : ∀ i, LimitBox C (g i)) (sg : Sample.Singular L rate)
    (a : L ≤ R) (i : Fin 6) :
    Integrable (spinPart L g rate (Column.tensor ψ j) i) (phaseMeasure t R D) :=
  lap_int c sg a (fun i => (cropped_limit L h i).1) (crop_bound h L) (crop_zero g L)
    l.probe l.smooth.continuous l.compact i

theorem law_int (h : Law S L s P d (cropped L g) Q) (R : ℝ) (i : Fin 6) :
    Integrable (lawPart Q (Column.tensor ψ j) i) (phaseMeasure t R D) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t c
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  obtain ⟨N,_,n⟩ := h.bound
  have m : Integrable (slots Q i) (phaseMeasure t R D) :=
    Integrable.of_bound (h.meas i).aestronglyMeasurable N (ae_of_all _ fun y => n i y.1 y.2)
  obtain ⟨B,b⟩ := (l.valid.supp i).exists_bound_of_continuous (l.diff i).continuous
  exact m.mul_bdd (((l.diff i).continuous.measurable.comp unpack.measurable).aestronglyMeasurable)
    (ae_of_all _ fun y => b (unpack y))

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
