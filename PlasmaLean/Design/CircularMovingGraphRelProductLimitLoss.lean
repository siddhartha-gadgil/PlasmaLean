/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPhases

/-! # Strong space-time convergence of the pressure controller -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {P : Parameters} {s : Sensors} {R : ℝ} {U : ℕ → X → Mild.Cell} {u : X → Mild.Cell}
    {τ : X → ℝ} [IsFiniteMeasure σ]

namespace RegionalLimit

variable (h : RegionalLimit σ P s R U u) (b : Calibrated)

include h

/-- Every regular scalar controller with converging cell readings has the
same strong local limit. This allows variable observation times. -/
theorem regular {f : ℝ → Mild.Cell → ℝ} (a : Reg f) (m : AEStronglyMeasurable τ σ)
    (c : ∀ᵐ x ∂σ, Reading (fun n => U n x) (u x) (f (τ x))) :
    StrongScalar σ (fun n x => f (τ x) (U n x)) (fun x => f (τ x) (u x)) := by
  obtain ⟨C,k⟩ := a.size
  exact StrongScalar.of_ae (fun n => a.joint.comp_aestronglyMeasurable (m.prodMk (h.seq n)))
    (a.joint.comp_aestronglyMeasurable (m.prodMk h.limit)) C.coe_nonneg
    (fun _ => ae_of_all _ fun _ => k _ _) (ae_of_all _ fun _ => k _ _) c

/-- Time-independent case of the strong limit for scalar controllers. -/
theorem sensor {f : Mild.Cell → ℝ} (a : Reg (fun _ => f))
    (c : ∀ᵐ x ∂σ, Reading (fun n => U n x) (u x) f) :
    StrongScalar σ (fun n x => f (U n x)) (fun x => f (u x)) :=
  h.regular a (τ := fun _ => 0) aestronglyMeasurable_const c

/-- Both pair pressures, incoming and outgoing, converge on this same family. -/
theorem pairPressure :
    StrongScalar σ (fun n x => lossU P (U n x)) (fun x => lossU P (u x)) ∧
    StrongScalar σ (fun n x => birthU P (U n x)) (fun x => birthU P (u x)) :=
  ⟨h.sensor (Window.fuel_reg P) (h.cells.mono fun _ g => g.reactions.2.1),
    h.sensor (Window.birth_reg P) (h.cells.mono fun _ g => g.reactions.2.2.2)⟩

/-- Deposited energy and signed pressure source in the controller. -/
theorem feedback :
    StrongScalar σ (fun n x => s.w.De (U n x)) (fun x => s.w.De (u x)) ∧
    StrongScalar σ (fun n x => s.w.GU b P (U n x)) (fun x => s.w.GU b P (u x)) ∧
    StrongScalar σ (fun n x => s.w.Pc b P (U n x)) (fun x => s.w.Pc b P (u x)) :=
  ⟨h.sensor (s.w.De_reg s.band) (h.cells.mono fun _ g => g.heat),
    h.sensor (s.w.GU_reg b P s.band) (h.cells.mono fun _ g => g.pressure b),
    h.sensor (s.w.Pc_reg b P s.band) (h.cells.mono fun _ g => g.power b)⟩

/-- The radiation sensor has its ordinary strong limit. -/
theorem radiation :
    StrongScalar σ (fun n x => s.v.lossRad b (U n x)) (fun x => s.v.lossRad b (u x)) :=
  h.sensor (s.v.lossRad_reg b) (h.cells.mono fun _ g => g.radiation b)

/-- Joint gate and cooling power in the regularized formula. -/
theorem cold :
    StrongScalar σ (fun n x => (s.theta b).value 0 (U n x))
      (fun x => (s.theta b).value 0 (u x)) ∧
    StrongScalar σ (fun n x => (s.coldPower b P).val 0 (U n x))
      (fun x => (s.coldPower b P).val 0 (u x)) :=
  ⟨h.regular (reg_activation (s.theta b)) aestronglyMeasurable_const
    (h.cells.mono fun _ g => g.gate b 0),
    h.regular (s.coldPower b P).reg aestronglyMeasurable_const
      (h.cells.mono fun _ g => g.coldPower b 0)⟩

/-- The energy sink on the physical pulse. Equality with the regular
expression is only required after multiplication by the common activation. -/
theorem removed :
    StrongScalar σ (fun n x => s.v.physicalGate b (U n x) * s.removed b P (U n x))
      (fun x => s.v.physicalGate b (u x) * s.removed b P (u x)) := by
  have e {z : Mild.Cell} (a : Box s.v.M z) :
      (s.theta b).value 0 z * (s.coldPower b P).val 0 z =
      s.v.physicalGate b z * s.removed b P z := by
    rw [← show (s.theta b).value 0 z = _ from s.v.physicalGate_eq b 0 a]
    by_cases v : (s.theta b).value 0 z = 0
    · rw [v,zero_mul,zero_mul]
    rw [s.removed_eq b P a v]
  obtain ⟨i,j⟩ := h.cold b
  exact (i.mul j).congr (fun n => (h.states.1 n).mono fun _ l => e l.box)
    (h.states.2.mono fun _ l => e l.box)

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
