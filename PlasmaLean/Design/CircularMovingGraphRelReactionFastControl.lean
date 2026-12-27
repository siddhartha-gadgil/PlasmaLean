/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionFastClock

/-! # Deposited power and signed pressure feedback on the same local fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

open Fields Real MeasureTheory Set Filter Topology Metric Mild Flight.Species
open Kernel.Local.Reaction (Parameters species_ae events lossU birthU birthK)
open scoped ENNReal NNReal

namespace Window

open Kernel.Local.Reaction (moment_caps lossU_lip birthU_lip)

/-- Any bounded nonnegative Lipschitz scalar test can be used as
time-independent regular feedback. -/
theorem static_reg {f : Cell → ℝ} {K : ℝ≥0} (l : LipschitzWith K f)
    {B : ℝ} (b : ∀ u, f u ∈ Icc 0 B) : Reg (fun _ => f) := by
  refine ⟨l.continuous.comp continuous_snd,⟨K,fun _ => l⟩,B.toNNReal,fun _ u => ?_⟩
  exact (Real.norm_of_nonneg (b u).1).le.trans ((b u).2.trans (le_coe_toNNReal _))

/-- The actual incident pressure loss is admissible regular feedback. -/
theorem fuel_reg (P : Parameters) : Reg (fun _ (u : Cell) => lossU P u) :=
  static_reg (lossU_lip P (p := 1) (Or.inl rfl)) (fun u => (moment_caps P u).2.1)

/-- The pressure of the actual helium births is admissible regular feedback. -/
theorem birth_reg (P : Parameters) : Reg (fun _ (u : Cell) => birthU P u) :=
  static_reg (birthU_lip P (p := 1) (Or.inl rfl)) (fun u => (moment_caps P u).2.2.2)

variable (w : Window) (b : Calibrated) (P : Parameters)

/-- Electron heat after subtracting the exact energy cost of slow helium. -/
def De (u : Cell) := w.Ptr u - 22.5 * w.J u

/-- Requested electron pressure rate, before common activation. -/
def GU (u : Cell) :=
  lossU P u - birthU P u + w.PU u - b.ash.pressure * w.J u

/-- Signed controller power using the calibrated slope of the two electron
profiles. Radiation and the cooling switch are applied after this calculation. -/
def Pc (u : Cell) :=
  w.De u - (b.high.energy - b.low.energy)/18 * w.GU b P u

/-- Regularity of the deposited heat. -/
theorem De_reg (h : w.AlphaBand) : Reg (fun _ => w.De) :=
  (w.Ptr_reg h).sub ((Reg.constant 22.5).mul w.J_reg)

/-- Regularity of the signed pressure correction. -/
theorem GU_reg (h : w.AlphaBand) : Reg (fun _ => w.GU b P) :=
  (((fuel_reg P).sub (birth_reg P)).add (w.PU_reg h)).sub
    ((Reg.constant b.ash.pressure).mul w.J_reg)

/-- Regularity of the signed controller power on the entire L¹ cell. -/
theorem Pc_reg (h : w.AlphaBand) : Reg (fun _ => w.Pc b P) :=
  (w.De_reg h).sub ((Reg.constant ((b.high.energy-b.low.energy)/18)).mul (w.GU_reg b P h))

/-- The transfer support ensures nonnegative deposition, with a uniform
upper bound independent of the phase ceiling and the electron window. -/
theorem De_bound (h : w.AlphaBand) (u : Cell) : w.De u ∈ Icc 0 105000 := by
  obtain ⟨k,_,p⟩ := w.transfer_bounds h u
  have n := (w.J_bound u).1
  unfold De
  exact ⟨by linarith only [k.1,n],by linarith only [p.2,n]⟩

/-- Heating power for the actual electron reset term. -/
def heating (h : w.AlphaBand) : Power where
  val _ := w.De
  joint := (w.De_reg h).joint
  L := (w.De_reg h).lip.choose
  lip := (w.De_reg h).lip.choose_spec
  max := 105000
  bound _ u := by
    norm_num
    exact w.De_bound h u

/-- All three formulas reduce to the physical controller whenever the
accepted fast count does not exceed four. -/
theorem feedback_eq {u : Cell} (n : w.number 4 u ≤ 4) :
    w.De u = 3*w.fastK u - 22.5*(3*w.number 4 u) ∧
    w.GU b P u = lossU P u - birthU P u + 3*w.fastU u -
      b.ash.pressure * (3*w.number 4 u) ∧
    w.Pc b P u = (3*w.fastK u - 22.5*(3*w.number 4 u)) -
      (b.high.energy-b.low.energy)/18 *
        (lossU P u - birthU P u + 3*w.fastU u - b.ash.pressure * (3*w.number 4 u)) := by
  obtain ⟨i,j,k⟩ := w.transfer_eq n
  simp only [Pc,De,GU,i,j,k,and_self]

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
