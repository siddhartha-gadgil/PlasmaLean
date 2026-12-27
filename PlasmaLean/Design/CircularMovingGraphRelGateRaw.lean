/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateLaw

/-! # Unrestricted collision scores and physical controller law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local
open Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

def rawScore (P : Parameters) (W : Space × Space → ℝ) (u : Cell) :=
  count volume volume (scaledRate P.c P.q * W) (fun x => u (0,x)) (fun x => u (1,x))

theorem score_raw (P : Parameters) (W : Space × Space → ℝ) {u : Cell}
    (j : Ceiling fuels P.A u) : score P W u = rawScore P W u := by
  have h := physical_fuels P j le_rfl
  have i := h.fixed 0 (Or.inl rfl)
  have k := h.fixed 1 (Or.inr rfl)
  unfold score rawScore count
  trans ∫ y, pairDensity (scaledRate P.c P.q * W) (fun x => u (0,x)) (fun x => u (1,x)) y
    ∂cap.prod cap
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i,
      Measure.quasiMeasurePreserving_snd.ae k] with y a b
    rw [pairDensity,pairDensity,a,b]
  rw [cap,Measure.prod_restrict,← incoming_prod]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have p : pairDensity (scaledRate P.c P.q) (fun x => u (0,x)) (fun x => u (1,x)) y = 0 :=
    not_ne_iff.mp (fun ne => hy (pair_support P.c P.q _ _ ne))
  simp only [pairDensity,Pi.mul_apply] at p ⊢
  rw [mul_right_comm, p,zero_mul]

def rawCount (u : Cell) (i : Fin 6) := ∫ x, u (i,x)

def rawMean (u : Cell) := (∫ x, u (2,x) * shellK (restEnergy Bosch.electron) x) / rawCount u 2

def rawGate (b : Calibrated) (u : Cell) :=
  let n := rawCount u
  smoothTransition ((4-(n 0+n 1+n 2+n 3+n 4))*(1.9)⁻¹) *
  smoothTransition ((n 2-0.6)*(0.15)⁻¹) *
  smoothTransition (rawMean u - (b.low.energy+1)) *
  smoothTransition ((b.high.energy-0.3-rawMean u)*(0.3)⁻¹)

def rawFast (u : Cell) := ∫ x, Window.alphaGate x * u (4,x)
def rawDeposit (u : Cell) :=
  3*(∫ x, Window.alphaGate x * u (4,x) * shellK Collision.A x) - 22.5*(3*rawFast u)

def rawPressure (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawScore P lostU u - rawScore P bornU u +
    3*(∫ x, Window.alphaGate x * u (4,x) * Kernel.pressureTest Collision.A x) -
      b.ash.pressure*(3*rawFast u)

def rawRadiation (u : Cell) :=
  let n := rawCount u
  (5.35/160.2176634)*10*n 2*(n 0+n 1+4*(n 3+n 4))*Real.sqrt (2*rawMean u/3)

def rawRemoved (b : Calibrated) (P : Parameters) (u : Cell) :=
  rawRadiation u + cooling (rawDeposit u - (b.high.energy-b.low.energy)/18 *
    rawPressure b P u) (rawRadiation u)

def rawLoss (b : Calibrated) (P : Parameters) (u : Cell) := rawGate b u * rawRemoved b P u

/-- Physical source on the six populations, with only the intrinsic fast-alpha
energy selection and controller activation. -/
def rawLaw (b : Calibrated) (P : Parameters) (u : Cell) (y : Flight.Species.Momentum) :=
  rawGate b u * (
    Kernel.Local.Reaction.physical P (fun p => u (0,p)) (fun p => u (1,p)) y +
    3 * (rawFast u * place 3 b.ash.density y - place 4 Window.alphaGate y * u y) +
    rawRemoved b P u / (rawCount u 2 * (rawMean u - b.low.energy)) *
      (rawCount u 2 * place 2 b.low.density y - place 2 (fun _ => 1) y * u y) +
    rawDeposit u / (rawCount u 2 * (b.high.energy - rawMean u)) *
      (rawCount u 2 * place 2 b.high.density y - place 2 (fun _ => 1) y * u y))

namespace Sensors

variable (s : Sensors) (b : Calibrated) (P : Parameters) {u : Cell}
    (h : Box s.v.M u) (j : Ceiling fuels P.A u) (a : s.w.χ = Window.alphaGate)
    (g : ∀ᵐ y ∂μ, s.v.χ y.2 * u y = u y)

include h g in
theorem raw_number (i : Fin 6) : s.v.number i u = rawCount u i := by
  rw [(s.counts h i).1]
  exact integral_congr_ae (species_ae g i)

include h g in
theorem raw_mean : s.v.meanEnergy u = rawMean u := by
  rw [Window.meanEnergy,← s.v.electrons_eq h,s.raw_number h g]
  exact congrArg (fun z => z / rawCount u 2)
    (integral_congr_ae ((species_ae g 2).mono fun x e =>
      congrArg (fun z => z * shellK (restEnergy Bosch.electron) x) e))

include h g in
theorem raw_gate : s.v.physicalGate b u = rawGate b u := by
  simp only [Window.physicalGate,Window.charged,← s.v.electrons_eq h,s.raw_number h g,
    s.raw_mean h g,rawGate]

include h a in
theorem raw_fast : s.w.number 4 u = rawFast u := by
  rw [(s.counts h 4).2,a,rawFast]

include h a in
theorem raw_deposit : s.deposited u = rawDeposit u := by
  rw [deposited,s.raw_fast h a,Window.fastK,Window.weighted,s.shared,h.fix,a,rawDeposit]

include h j a g

theorem raw_removed : s.removed b P u = rawRemoved b P u := by
  have r : s.radiated u = rawRadiation u := by
    simp only [radiated,Window.ions,← s.v.electrons_eq h,s.raw_number h g,s.raw_mean h g,
      rawRadiation]
  have d : s.pressureRate b P u = rawPressure b P u := by
    rw [pressureRate,lossU,birthU,score_raw P _ j,score_raw P _ j,s.raw_fast h a,
      Window.fastU,Window.weighted,s.shared,h.fix,a,rawPressure]
  rw [removed,requested,r,s.raw_deposit h a,d,rawRemoved]

theorem raw_loss : s.v.physicalGate b u * s.removed b P u = rawLoss b P u := by
  rw [s.raw_gate b h g,s.raw_removed b P h j a g,rawLoss]

theorem raw_eq : ∀ᵐ y ∂μ, s.law b P u y = rawLaw b P u y := by
  filter_upwards [g] with y e
  have d : place 2 s.v.χ y * u y = place 2 (fun _ => 1) y * u y := by
    by_cases q : y.1 = 2 <;> simp [place,q,e]
  simp only [law,s.raw_gate b h g,s.raw_removed b P h j a g,s.raw_deposit h a,
    ← s.v.electrons_eq h,s.raw_number h g,s.raw_mean h g,Window.source,s.raw_fast h a,
    a,d,rawLaw]

end Sensors

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
