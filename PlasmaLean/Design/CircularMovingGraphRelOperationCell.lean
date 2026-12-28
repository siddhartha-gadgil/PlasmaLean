/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarRaw
public import PlasmaLean.Design.CircularMovingGraphRelReactionPressureLaw

/-! # Activated particle and energy rates on the actual local state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

/-- Normalized event count. The multiplier is evaluated on all six distributions. -/
def events (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawGate b u * rawScore P 1 u

/-- Activated number of fast-to-slow transfers per unit time. -/
def transfers (b : Calibrated) (u : Cell) := rawGate b u * (3 * rawFast u)

/-- Total deposited kinetic power, including the energy retained by the slow ions. -/
def deposit (b : Calibrated) (u : Cell) :=
  rawGate b u * (rawDeposit u + 22.5 * (3 * rawFast u))

/-- Incoming kinetic energy of the two consumed fuel ions. -/
def fuelK (z : Space × Space) := shellK Collision.D z.1 + shellK Collision.T z.2

def lossK (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawGate b u * rawScore P fuelK u

def produced (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawGate b u * rawScore P bornK u

def radiation (b : Calibrated) (u : Cell) := rawGate b u * rawRadiation u

/-- Total power removed by free-free emission and the controller. -/
def removed (b : Calibrated) (P : Parameters) (u : Cell) := rawLoss b P u

def extracted (b : Calibrated) (P : Parameters) (u : Cell) :=
  removed b P u - radiation b u

theorem deposit_formula (b : Calibrated) (u : Cell) :
    deposit b u = rawGate b u * (3 * ∫ p, Window.alphaGate p * u (4,p) * shellK Collision.A p) := by
  rw [deposit,rawDeposit,sub_add_cancel]

/-- A witness whose outer window is identically one throughout the momentum cap.
It will only be used to prove identities and bounds on the raw rates. -/
def witness {M : ℝ} (p : 0 ≤ M) (L : ℝ) :=
  Sensors.radial M p (max L (Collision.A + 7000)) (le_max_right _ _)

variable {M L : ℝ} {P : Parameters} {u : Cell} {s : Sensors}

structure Covered (P : Parameters) (s : Sensors) (L : ℝ) (u : Cell) : Prop
    extends StoppedCell P s L u where
  band : s.w.χ = Window.alphaGate
  full : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * u y = u y

theorem cover (a : Packed P M L u) :
    Covered P (witness a.nonneg L) L u := by
  refine ⟨⟨a.box,a.fuel,a.support⟩,rfl,?_⟩
  filter_upwards [a.support] with y e
  by_cases v : y.2 ∈ closedBall (0:Space) L
  · rw [mem_closedBall,dist_zero_right] at v
    exact congrArg (fun r => r * u y)
      (Window.outer_plateau M a.nonneg _ y.2 (v.trans (le_max_left L (Collision.A+7000)))) |>.trans
      (one_mul _)
  simp [e v]

namespace Covered
variable (a : Covered P s L u) (b : Calibrated)
include a

theorem gate (t : ℝ) : (s.theta b).value t u = rawGate b u :=
  (s.v.physicalGate_eq b t a.box).trans (s.raw_gate b a.box a.full)

theorem count (t : ℝ) :
    (s.theta b).value t u * Kernel.Local.Reaction.events P u = events b P u := by
  rw [a.gate b t,events,← score_raw P _ a.fuel,score_one]

theorem test {φ : Species.Momentum → ℝ} (c : ∀ i, Continuous (fun x => φ (i,x))) :
    Integrable (fun y => rawLaw b P u y * φ y) Species.μ ∧
    (∫ y, rawLaw b P u y * φ y ∂Species.μ) =
      integralTest φ (activated P (Or.inl rfl) (s.theta b) 0 u) +
      integralTest φ (s.gain b P 0 u - Sensors.shift P • u) := by
  have e : (fun y => s.law b P u y * φ y) =ᵐ[Species.μ] fun y => rawLaw b P u y * φ y := by
    filter_upwards [s.raw_eq b P a.box a.fuel a.band a.full] with y h
    rw [h]
  refine ⟨(a.law b 0 c).1.congr e,?_⟩
  rw [← integral_congr_ae e,(a.law b 0 c).2,(a.combined b 0 c).2,(a.reaction b 0 c).2,
    (a.gain b 0 c).2]
  ring
end Covered

theorem slot (f : Species.Momentum → ℝ) (i : Fin 6) (φ : Space → ℝ) :
    (∫ y, f y * place i φ y ∂Species.μ) = ∫ x, f (i,x) * φ x := by
  rw [← place_integral i (fun x => f (i,x) * φ x)]
  apply integral_congr_ae
  filter_upwards with ⟨j,x⟩
  by_cases h : j = i <;> simp [place,h]

theorem slot_cont (i : Fin 6) {φ : Space → ℝ} (c : Continuous φ) (j : Fin 6) :
    Continuous (fun x => place i φ (j,x)) := by
  by_cases h : j = i <;> simp [place,h,c,continuous_const]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
