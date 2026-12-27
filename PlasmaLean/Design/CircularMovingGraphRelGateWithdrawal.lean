/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateRadiation
public import PlasmaLean.Design.CircularMovingGraphRelGate

/-! # Smooth local cooling and total power withdrawn from the electrons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

/-- Global power per reference electron. Only the excess over radiation is switched. -/
def cooling (p r : ℝ) := (p-r) * smoothTransition (p-r)

theorem cooling_nonneg (p r : ℝ) : 0 ≤ cooling p r := by
  rcases le_total p r with h | h
  · simp [cooling,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  exact mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _)

theorem cooling_bound {p r L : ℝ} (a : p ≤ L) (d : r ≤ L) : r + cooling p r ≤ L := by
  have g := smoothTransition.nonneg (p-r)
  have l := sub_nonneg.mpr (smoothTransition.le_one (p-r))
  unfold cooling
  linarith [mul_le_mul_of_nonneg_right a g,mul_le_mul_of_nonneg_right d l]

theorem cooling_full {p r : ℝ} (h : 1 ≤ p-r) : r + cooling p r = p := by
  rw [cooling,smoothTransition.one_of_one_le h,mul_one]
  ring

namespace Window
variable (w : Window) (b : Calibrated) {f : Cell → ℝ}

def withdrawn (f : Cell → ℝ) (u : Cell) :=
  w.lossRad b u + cooling (f u) (w.lossRad b u)

theorem withdrawn_reg (a : Reg (fun _ => f)) : Reg (fun _ => w.withdrawn b f) := by
  have d := a.sub (w.lossRad_reg b)
  exact (w.lossRad_reg b).add (d.mul d.switch)

variable {L : ℝ}

def withdrawal (a : Reg (fun _ => f)) (d : 200 ≤ L) (l : ∀ u, f u ≤ L) : Power where
  val _ := w.withdrawn b f
  joint := (w.withdrawn_reg b a).joint
  L := (w.withdrawn_reg b a).lip.choose
  lip := (w.withdrawn_reg b a).lip.choose_spec
  max := ⟨L,by linarith⟩
  bound _ u := ⟨add_nonneg (w.lossRad_range b u).1 (cooling_nonneg _ _),
    cooling_bound (l u) ((w.lossRad_range b u).2.trans d)⟩

variable (a : Reg (fun _ => f)) (d : 200 ≤ L) (l : ∀ u, f u ≤ L)

theorem lossRad_eq (t : ℝ) (u : Cell) : w.lossRad b u = (w.radiation b).val t u := by
  rw [radiation,(w.has_radiation b).choose_spec.1]

/-- The switch sees the physical, unscaled radiation and electron kinetic mean
whenever the common activation is nonzero. -/
theorem withdrawal_live {u : Cell} {t : ℝ} (h : Box w.M u)
    (z : (w.gate b).value t u ≠ 0) :
    let r := (5.35/160.2176634)*10*w.electrons u*w.ions u*
      Real.sqrt (2*w.meanEnergy u/3)
    (w.withdrawal b a d l).val t u = r + cooling (f u) r := by
  obtain ⟨c,e,k⟩ := w.gate_physical b h z
  change w.withdrawn b f u = _
  rw [withdrawn,w.lossRad_eq b t,w.radiation_eq b t u c.le,w.electrons_eq h,
    w.mean_eq b h e.le (Ioo_subset_Icc_self k)]

theorem withdrawal_full {u : Cell} (t : ℝ) (z : 1 ≤ f u - (w.radiation b).val t u) :
    (w.withdrawal b a d l).val t u = f u := by
  rw [← w.lossRad_eq b t] at z
  exact cooling_full z

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
