/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPush

/-! # Space-time limit of the controlled relativistic source -/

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
    {ψ : X → Flight.Species.Momentum → ℝ}
    {τ : X → ℝ} [IsFiniteMeasure σ]

namespace RegionalLimit

variable (h : RegionalLimit σ P s R U u) (b : Calibrated) (d : LabTest σ ψ)

include h d

/-- Strong local convergence of the shifted reaction, including both
physical daughter distributions and the same activation used for cooling. -/
theorem reaction (m : AEStronglyMeasurable τ σ) :
    StrongScalar σ
      (fun n x => integralTest (ψ x) (Mild.reaction P (s.theta b) (τ x) (U n x)))
      (fun x => integralTest (ψ x) (Mild.reaction P (s.theta b) (τ x) (u x))) := by
  obtain ⟨_,_,⟨a⟩⟩ := Mild.reaction_term P (s.theta b) 1
  exact h.source d m a (h.cells.mono fun x c => c.reaction b (τ x) (d.slot x))

/-- Strong local convergence of the shifted transfer gain. -/
theorem gain (m : AEStronglyMeasurable τ σ) :
    StrongScalar σ (fun n x => integralTest (ψ x) (s.gain b P (τ x) (U n x)))
      (fun x => integralTest (ψ x) (s.gain b P (τ x) (u x))) :=
  h.source d m (s.term b P 1) (h.cells.mono fun x c => c.gain b (τ x) (d.slot x))

/-- Strong local convergence of the full positive gain used in the evolution. -/
theorem combined (m : AEStronglyMeasurable τ σ) :
    StrongScalar σ
      (fun n x => integralTest (ψ x)
        (Mild.combined P (s.theta b) (s.gain b P) (τ x) (U n x)))
      (fun x => integralTest (ψ x) (Mild.combined P (s.theta b) (s.gain b P) (τ x) (u x))) := by
  obtain ⟨_,_,⟨a⟩⟩ := Mild.reaction_term P (s.theta b) 1
  exact h.source d m (a.add (s.term b P 1))
    (h.cells.mono fun x c => c.combined b (τ x) (d.slot x))

/-- Strong convergence of the unshifted, physical, signed source in local
space-time L¹ and L² after testing in momentum. The activation, transfer
and both electron resets are retained, including inactive cells. -/
theorem law :
    StrongScalar σ (fun n x => ∫ y, s.law b P (U n x) y * ψ x y ∂μ)
      (fun x => ∫ y, s.law b P (u x) y * ψ x y ∂μ) := by
  have k := (h.combined b d (τ := fun _ => 0) aestronglyMeasurable_const).sub
    ((StrongScalar.constant (P.loss + Sensors.shift P)).mul (h.whole d))
  exact k.congr
    (fun n => (h.states.1 n).mono fun x c => (c.law b 0 (d.slot x)).2.symm)
    (h.states.2.mono fun x c => (c.law b 0 (d.slot x)).2.symm)

/-- Strong convergence of just the signed transfer, without reaction
or the positive evolution shift. -/
theorem transfer (m : AEStronglyMeasurable τ σ) :
    StrongScalar σ
      (fun n x => integralTest (ψ x) (s.gain b P (τ x) (U n x) - Sensors.shift P • U n x))
      (fun x => integralTest (ψ x) (s.gain b P (τ x) (u x) - Sensors.shift P • u x)) := by
  have k := (h.gain b d m).sub ((StrongScalar.constant (Sensors.shift P)).mul (h.whole d))
  exact k.congr
    (fun n => (h.states.1 n).mono fun x c =>
      sub_eq_of_eq_add ((c.gain b (τ x) (d.slot x)).2))
    (h.states.2.mono fun x c => sub_eq_of_eq_add ((c.gain b (τ x) (d.slot x)).2))

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
