/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermalRaw

/-! # Active helium and thermal power -/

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

open Rel.Transfer Kernel.Local.Reaction
variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem cell_loss (ht : t ∈ Icc 0 10) : cellTest z t lostU = z.control.r.loss t := by
  rw [cellTest,reaction_eq z ht tests_continuous.1.measurable,
    show lostU ∘ momenta a.θ = incidentU a.θ from funext (lostU_scaled (by linarith [a.ht.1]))]
  rfl

theorem cell_birth (ht : t ∈ Icc 0 10) : cellTest z t bornU = z.control.r.pressure t := by
  rw [cellTest,reaction_eq z ht tests_continuous.2.2.measurable]
  change _ = z.eventTest (hαU a.θ isotropic Subtype.val) t
  unfold Zone.eventTest Burn.spent
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases n : kernel c a.θ y = 0
  · simp [n]
  rw [Function.comp_apply,(born_scaled (by linarith [a.ht.1]) n).2]

namespace Measurements
variable {z} {u : Cell} (h : Measurements z u t)
include h

theorem alpha_test (g : Space → ℝ) (m : Measurable g) :
    (∫ x, Window.alphaGate x * u (4,x) * g x) = N * ∫ x, g x ∂z.helium t := by
  simp_rw [mul_comm (Window.alphaGate _) (u _),mul_assoc]
  rw [h 4 (fun x => Window.alphaGate x * g x) (Window.alphaGate_smooth.continuous.measurable.mul m)]
  congr 1
  apply integral_congr_ae
  filter_upwards [(product_support a.ht z.d t).1] with x hx
  have k : Window.alphaGate x = 1 := Window.fast_plateau 0 le_rfl x (by
    change shellK Collision.A x ∈ Ioo 1700 6100 at hx
    constructor <;> linarith [hx.1,hx.2])
  rw [k,one_mul]

theorem fast (ht : t ∈ Icc 0 10) : rawFast u = N * z.s.fast t := by
  have p : (z.helium t).real univ = z.s.fast t := by
    have j := (z.emissions ht).1
    change (z.helium t).real univ + (z.s.burn t-z.s.fast t) = _ at j
    linarith
  simpa [rawFast,p] using h.alpha_test (fun _ => 1) measurable_const

theorem deposit (ht : t ∈ Icc 0 10) : rawDeposit u = N * z.control.heat t := by
  have j : (∫ x, shellK Collision.A x ∂z.helium t) = z.s.energy t :=
    (alpha_moments z.fit a.ht z.d z.s ht).1
  rw [rawDeposit,h.fast ht,h.alpha_test (shellK _) (kinetic_meas _),j]
  change _ = N * (3 * z.s.energy t - 22.5 * (3 * z.s.fast t))
  ring

theorem radiation (ht : t ∈ Icc 0 10) : rawRadiation u = N * z.control.B t := by
  unfold rawRadiation
  dsimp only
  rw [h.mean ht,h.electron ht,(h.nuclei ht).1,(h.nuclei ht).2,Control.B]
  change _ = N * (5.35 / 160.2176634 * 10 * N * (1 + 2 * z.s.burn t) * √(2*z.control.k t/3))
  ring

variable {P : Parameters}
    (hl : rawScore P lostU u = N * cellTest z t lostU)
    (hb : rawScore P bornU u = N * cellTest z t bornU)

include hl hb

theorem pressure (ht : t ∈ Icc 0 10) : rawPressure a.p P u = N * z.control.G t := by
  have j : (∫ x, pressureTest Collision.A x ∂z.helium t) = z.s.weight t :=
    (alpha_moments z.fit a.ht z.d z.s ht).2
  rw [rawPressure,h.fast ht,h.alpha_test _ (pressure_meas _),j,hl,hb,
    cell_loss z ht,cell_birth z ht,Control.G]
  change _ = N * (z.control.r.loss t-z.control.r.pressure t + 3*z.s.weight t -
    a.p.ash.pressure*(3*z.s.fast t))
  ring

theorem removed (ht : t ∈ Icc 0 10) :
    rawRemoved a.p P u = N * (z.control.B t + z.control.C t) := by
  rw [rawRemoved,h.radiation ht,h.deposit ht,h.pressure hl hb ht]
  have eq : N*z.control.heat t - (a.p.high.energy-a.p.low.energy)/18*(N*z.control.G t) =
      N*z.control.power t := by
    change _ = N * (z.control.heat t - (a.p.high.energy-a.p.low.energy)/18*z.control.G t)
    ring
  rw [eq,cooling,← mul_sub]
  change _ = N * (z.control.B t + (z.control.power t-z.control.B t) *
    smoothTransition (N*(z.control.power t-z.control.B t)))
  ring

end Measurements
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
