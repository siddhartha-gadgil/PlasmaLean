/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferElectron
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Window
variable (w : Window) (b : Calibrated) {e₀ : ℝ} (p : 0 < e₀)
  (θ : Activation 1) (C D : Power)

def electrons (u : Cell) := ∫ x, w.χ x * u (2,x)
def meanEnergy (u : Cell) := (∫ x, w.χ x * u (2,x) * shellK (restEnergy Bosch.electron) x) /
  w.electrons u

theorem electrons_eq {u : Cell} (h : Box w.M u) : w.number 2 u = w.electrons u := by
  rw [number,h.fix,electrons]

theorem mean_eq {u : Cell} (h : Box w.M u) (lo : e₀ ≤ w.electrons u)
    (g : w.meanEnergy u ∈ Icc (b.low.energy + 1) (b.high.energy - 0.3)) :
    w.mean b e₀ u = w.meanEnergy u := by
  rw [mean,eStar,w.electrons_eq h,max_eq_left lo,kinetic,h.fix]
  change max (min (w.meanEnergy u) _) _ = _
  rw [min_eq_left g.2,max_eq_left g.1]

def Active (e₀ : ℝ) (θ : Activation 1) :=
  ∀ t u, Box w.M u → θ.value t u ≠ 0 → e₀ ≤ w.electrons u ∧
    w.meanEnergy u ∈ Icc (b.low.energy + 1) (b.high.energy - 0.3)

theorem physical (act : w.Active b e₀ θ) (t : ℝ) {u : Cell} (h : Box w.M u) :
    (w.coldRate b p θ C).val t u = θ.value t u * C.val t u /
      (w.electrons u * (w.meanEnergy u - b.low.energy)) ∧
    (w.hotRate b p θ D).val t u = θ.value t u * D.val t u /
      (w.electrons u * (b.high.energy - w.meanEnergy u)) := by
  change θ.value t u * C.val t u / (w.eStar e₀ u * (w.mean b e₀ u - b.low.energy)) = _ ∧
    θ.value t u * D.val t u / (w.eStar e₀ u * (b.high.energy - w.mean b e₀ u)) = _
  by_cases a : θ.value t u = 0
  · simp [a]
  obtain ⟨l,g⟩ := act t u h a
  rw [w.mean_eq b h l g,eStar,w.electrons_eq h,max_eq_left l]
  exact ⟨rfl,rfl⟩

theorem budget (act : w.Active b e₀ θ) (t : ℝ) {u : Cell} (h : Box w.M u) :
    (w.hotRate b p θ D).val t u * (w.number 2 u * b.high.energy - w.kinetic u) +
    (w.coldRate b p θ C).val t u * (w.number 2 u * b.low.energy - w.kinetic u) =
      θ.value t u * (D.val t u - C.val t u) := by
  obtain ⟨l,r⟩ := w.physical b p θ C D act t h
  rw [l,r,w.electrons_eq h]
  by_cases a : θ.value t u = 0
  · simp [a]
  obtain ⟨j,g⟩ := act t u h a
  have e := p.trans_le j
  have h₁ : 0 < w.meanEnergy u - b.low.energy := by linarith [g.1]
  have h₂ : 0 < b.high.energy - w.meanEnergy u := by linarith [g.2]
  have k : w.kinetic u = w.meanEnergy u * w.electrons u := by
    rw [meanEnergy,div_mul_cancel₀ _ e.ne',kinetic,h.fix]
  rw [k]
  field_simp
  ring
