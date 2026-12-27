/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierCutStream

/-! # The physical adjoint inside the two-point test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

def flowChange (η : ℝ) (V : Y → Y) (x : Y × Y) :=
  fderiv ℝ (rectangle η η) (x.2-x.1) (V x.2-V x.1)

theorem on_axis (t : ℝ) (y : Y)
    (h : Line.electric H (normalCurrent r) (t,y.1) = signalE r (t,y.1) ∧
      Line.magnetic H (normalCurrent r) (t,y.1) = signalB r (t,y.1)) (i : Fin 6) :
    (((1:ℝ),(speciesFlow r i t y).1),(speciesFlow r i t y).2) =
      ((1,Kinetic.velocity (i,y.2) 2),chargeForce r i (t,y.1) y.2) := by
  rw [chargeForce,h.1,h.2]
  rfl

def expansion (ψ ψ' k k' χ χ' g g' : ℝ) :=
  ψ' * χ * g * k + ψ * (χ * (g' * k + g * k') + χ' * g * k)

theorem split (a : Factor T (2*P₀) A v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z₀) (b : 0 < P₀) (t : ℝ) (x : Y × Y)
    (law : ∀ s, 0 < s → angle i s = α/s^3)
    (h : Line.electric H (normalCurrent r) (t,x.1.1) = signalE r (t,x.1.1) ∧
      Line.magnetic H (normalCurrent r) (t,x.1.1) = signalB r (t,x.1.1)) :
    let W := probe η Z₀ P₀ ψ G
    let χ := Radial.ringCut Z₀ P₀ (2*η)
    let V := speciesFlow r i t
    adjoint α η (W t) (timePart W t) V x =
      expansion (ψ t) (deriv ψ t) (rectangle η η (x.2-x.1)) (flowChange η V x)
        (χ x.1) (fderiv ℝ χ x.1 (V x.1)) (G ((t,x.1.1),x.1.2))
        (applied r i G (t,x.1.1) x.1.2) := by
  dsimp only
  have c := cut_smooth a j p z b
  rw [adjoint,probe_angular a j p z b]
  unfold probe
  rw [pair_stream c,pairedDrift,cut_stream a j p z b]
  simp only [on_axis r t x.1 h i,applied,expansion,cut,flowChange]
  by_cases m : Radial.ringCut Z₀ P₀ (2*η) x.1 = 0
  · rw [m]
    ring
  have l : 2*η ≤ ‖x.1.2‖ := le_of_not_gt fun n =>
    m ((Radial.annulus z b (by positivity : 0 < 2*η)).off _ n)
  rw [coefficient,softRate_eq α p (by linarith : η ≤ ‖x.1.2‖),
    law _ (by linarith : 0 < ‖x.1.2‖)]
  ring

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
