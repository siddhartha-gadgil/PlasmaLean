/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateRegular

/-! # Regularity of the charged particle count and electron mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

namespace Window

variable (w : Window) (b : Calibrated)

include b in
theorem number_nonneg (i : Fin 6) (u : Cell) : 0 ≤ w.number i u := by
  rw [← w.reset_count b.ash i i]
  exact (w.reset b.ash i i).count_nonneg u

include b in
theorem number_reg (i : Fin 6) : Reg (fun _ => w.number (p:=1) i) := by
  obtain ⟨L,l⟩ := w.number_lip b i
  let a := w.reset b.ash i i
  obtain ⟨C,c,h⟩ := a.loss_size (p:=1)
  refine ⟨l.continuous.comp continuous_snd,⟨L,fun _ => l⟩,⟨C,c⟩,fun _ u => ?_⟩
  rw [← w.reset_count b.ash i i,Block.count]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (h u))
  rw [L1.norm_eq_integral_norm]
  exact le_of_eq (integral_congr_ae ((a.loss_eq u).mono fun _ j => congrArg norm j.symm))

def charged (u : Cell) := w.number 0 u + w.number 1 u + w.number 2 u +
  w.number 3 u + w.number 4 u

include b in
theorem charged_reg : Reg (fun _ => w.charged) :=
  ((((w.number_reg b 0).add (w.number_reg b 1)).add (w.number_reg b 2)).add
    (w.number_reg b 3)).add (w.number_reg b 4)

theorem mean_reg {e₀ : ℝ} (p : 0 < e₀) : Reg (fun _ => w.mean b e₀) := by
  obtain ⟨L,h⟩ := w.mean_lip b p
  refine ⟨h.continuous.comp continuous_snd,⟨L,fun _ => h⟩,
    ‖b.low.energy+1‖₊ + ‖b.high.energy-0.3‖₊,fun _ u => ?_⟩
  obtain ⟨i,j⟩ := w.bounds b (e₀:=e₀) u
  simp only [NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (b.low.energy+1),abs_nonneg (b.high.energy-0.3)],
    by linarith [le_abs_self (b.high.energy-0.3),abs_nonneg (b.low.energy+1)]⟩

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
