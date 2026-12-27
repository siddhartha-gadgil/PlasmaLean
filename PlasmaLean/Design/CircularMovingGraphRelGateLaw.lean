/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGatePhysical
public import PlasmaLean.Design.CircularMovingGraphRelGateMoment
public import PlasmaLean.Design.CircularMovingGraphRelMildPrepared

/-! # Physical identification of the full controlled source on the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

open Kernel.Local.Reaction (Parameters)

/-- The gate multiplies all four terms once. Divisions on an inactive
cell may use the field convention for division by zero. -/
def Sensors.law (s : Sensors) (b : Calibrated) (P : Parameters)
    (u : Cell) (y : Flight.Species.Momentum) :=
  s.v.physicalGate b u * (
    Kernel.Local.Reaction.physical P (fun p => u (0,p)) (fun p => u (1,p)) y +
    3 * s.w.source b.ash 4 3 u y +
    s.removed b P u / (s.v.electrons u * (s.v.meanEnergy u - b.low.energy)) *
      s.v.source b.low 2 2 u y +
    s.deposited u / (s.v.electrons u * (b.high.energy - s.v.meanEnergy u)) *
      s.v.source b.high 2 2 u y)

namespace Sensors

variable (s : Sensors) (b : Calibrated) (P : Parameters)

theorem law_eq (t : ℝ) {u : Cell} (h : Box s.v.M u) :
    ∀ᵐ y ∂μ, actual P (s.theta b) (shift P) (s.gain b P) t u y = s.law b P u y := by
  have j : Box s.w.M u := by rwa [s.shared]
  obtain ⟨a,c,d⟩ := s.coefficients b P t h
  have g : (s.theta b).value t u = s.v.physicalGate b u := s.v.physicalGate_eq b t h

  filter_upwards [s.w.triple_ae s.v b (s.alphaRate b) (s.coldRate b P)
    (s.hotRate b) t j h] with y e
  change s.gain b P t u y - shift P*u y = _ at e
  rw [actual,g,e,a,c,d,law]
  ring

/-- The intrinsic window tests need no amplitude clipping at any positive
input in the phase box. -/
theorem counts {u : Cell} (h : Box s.v.M u) (i : Fin 6) :
    s.v.number i u = (∫ x, s.v.χ x * u (i,x)) ∧
    s.w.number i u = (∫ x, s.w.χ x * u (i,x)) := by
  rw [Window.number,Window.number,s.shared,h.fix]
  exact ⟨rfl,rfl⟩

open MaxwellGroup Flight

variable {e T N Q R δ : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {a : Mild.Source (charges e) T (P.loss+shift P) P.A N Q (combined P (s.theta b) (s.gain b P))}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}

def follows (a : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
    (combined P (s.theta b) (s.gain b P))) (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (f : ℝ → Total) : Prop :=

  ∀ t ∈ Icc 0 T, ∀ᵐ x, Box s.v.M (atPoint (f t) x) ∧
    Ceiling fuels P.A (atPoint (f t) x) ∧ ∀ᵐ y ∂Flight.Species.μ,
      a.net h δ t (f t) (x,y) =
        s.law b P (atPoint (f t) x) y + diffusion rate δ (f t) x y

theorem follows_of_pulse (n : 0 ≤ N) (l : P.A+T*N ≤ s.v.M)
    (v : Mild.Pulse a h masses masses_pos k p D δ R x₀ u₀ u f) :
    s.follows b P a h δ f := by
  intro t ht
  have m := (v.evolution.box t ht).mono
    ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 n) _).trans l)
  filter_upwards [RelFiber.curry_box ENNReal.one_ne_top m,(v.fuel t ht).fiber,
    v.physical P (s.theta b) t ht] with x i j r
  refine ⟨i,j,?_⟩
  filter_upwards [r,s.law_eq b P t i] with y h₁ h₂
  rw [h₁,atPoint,h₂]

end Sensors

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
