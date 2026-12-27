/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryProbe
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermalSource
public import PlasmaLean.Design.CircularMovingGraphRelColumnFusionLaw

/-! # From calibrated source tests to the radial evolution equation -/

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

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

variable {P : Parameters} {s : Transfer.Sensors}

theorem tested (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Icc 0 10)
    (i : Fin 6) (g : Space → ℝ) (cg : Continuous g) (sg : HasCompactSupport g) :
    (∫ x, Transfer.rawLaw a.p P (p.cell t) (i,x) * g x) = N * speciesSource z i g t := by
  by_cases u : i = 2
  · subst i
    exact (p.electron_test ht hc hq cg).2
  by_cases w : i = 3
  · subst i
    exact (p.slow_test ht P cg).2
  exact p.fusion_law hc hq ht i u w cg sg

theorem physical (b : Box s.v.M (p.cell t)) (j : Box P.A (p.cell t))
    (f : s.w.χ = Transfer.Window.alphaGate)
    (g : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * p.cell t y = p.cell t y) :
    ∀ᵐ y ∂Species.μ,
      combined P (s.theta a.p) (s.gain a.p P) t (p.cell t) y -
        (P.loss + Transfer.Sensors.shift P) * p.cell t y =
      Transfer.rawLaw a.p P (p.cell t) y := by
  have k : Ceiling fuels P.A (p.cell t) := by
    filter_upwards [j] with _ m _
    exact m
  filter_upwards [combined_eq P (s.theta a.p) (Transfer.Sensors.shift P) k (s.gain a.p P) t,
    s.law_eq a.p P t b,s.raw_eq a.p P b k f g] with y v w q
  rw [v,w,q]

theorem ode (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Ioo 0 10)
    (b : Box s.v.M (p.cell t)) (j : Box P.A (p.cell t))
    (f : s.w.χ = Transfer.Window.alphaGate)
    (g : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * p.cell t y = p.cell t y) :
    ∀ᵐ y ∂Species.μ, dt p.profile t y =
      combined P (s.theta a.p) (s.gain a.p P) t (p.cell t) y -
        (P.loss + Transfer.Sensors.shift P) * p.cell t y := by
  have e := p.physical b j f g
  have i := (L1.integrable_coeFn (combined P (s.theta a.p) (s.gain a.p P) t (p.cell t))).sub
    ((L1.integrable_coeFn (p.cell t)).const_mul (P.loss + Transfer.Sensors.shift P))
  have l : Integrable (Transfer.rawLaw a.p P (p.cell t)) Species.μ := i.congr e
  filter_upwards [p.derivative ht l (p.tested hc hq (Ioo_subset_Icc_self ht)),e] with y v w
  exact v.trans w.symm

end Inventory

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
