/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitTransfer

/-! # The full controlled source and its physical signed limit -/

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

variable {P : Parameters} {R : ℝ} {s : Sensors} {v : ℕ → Mild.Cell} {u : Mild.Cell}
    {φ : Flight.Species.Momentum → ℝ}

variable (b : Calibrated) (t : ℝ) (c : ∀ i, Continuous (fun x => φ (i,x)))

include c

/-- Reaction shift is linear, with an integrable signed remainder. -/
theorem StoppedCell.reaction (a : StoppedCell P s R u) :
    Integrable (fun y => Mild.reaction P (s.theta b) t u y * φ y) μ ∧
    integralTest φ (Mild.reaction P (s.theta b) t u) =
      P.loss * integralTest φ u + integralTest φ (activated P (Or.inl rfl) (s.theta b) t u) := by
  obtain ⟨i,e⟩ := integralTest_smul (a.integrable c) P.loss
  rw [← e]
  exact integralTest_add i (activated_integrable P u (Or.inl rfl) (s.theta b) t
    (φ := Function.curry φ) c)

/-- The physical reaction gain converges with its actual activation. -/
theorem CellLimit.reaction (h : CellLimit P s R v u) :
    Reading v u (fun z => integralTest φ (Mild.reaction P (s.theta b) t z)) := by
  unfold Reading
  simp_rw [fun n => ((h.seq n).reaction b t c).2,(h.limit.reaction b t c).2]
  exact ((Reading.const P.loss).mul (h.whole c)).add
    (G := fun z => integralTest φ (activated P (Or.inl rfl) (s.theta b) t z))
    (h.narrow.activated_test (φ := Function.curry φ) (Or.inl rfl) (s.theta b) c t (h.gate b t))

/-- Splitting a weak test of the entire shifted gain is legitimate. -/
theorem StoppedCell.combined (a : StoppedCell P s R u) :
    Integrable (fun y => Mild.combined P (s.theta b) (s.gain b P) t u y * φ y) μ ∧
    integralTest φ (Mild.combined P (s.theta b) (s.gain b P) t u) =
      integralTest φ (Mild.reaction P (s.theta b) t u) +
      integralTest φ (s.gain b P t u) :=
  integralTest_add (a.reaction b t c).1 (a.gain b t c).1

/-- The full positive gain converges weakly on each limiting cell. -/
theorem CellLimit.combined (h : CellLimit P s R v u) :
    Reading v u (fun z => integralTest φ (Mild.combined P (s.theta b) (s.gain b P) t z)) := by
  unfold Reading
  simp_rw [fun n => ((h.seq n).combined b t c).2,(h.limit.combined b t c).2]
  exact (h.reaction b t c).add (h.gain b t c)

/-- Testing the physical formula after removing the common shift.
The formula uses actual fuel populations and unregularized sensor readings. -/
theorem StoppedCell.law (a : StoppedCell P s R u) :
    Integrable (fun y => s.law b P u y * φ y) μ ∧
    (∫ y, s.law b P u y * φ y ∂μ) =
      integralTest φ (Mild.combined P (s.theta b) (s.gain b P) t u) -
      (P.loss + Sensors.shift P) * integralTest φ u := by
  let r := P.loss + Sensors.shift P
  let G := Mild.combined P (s.theta b) (s.gain b P) t u
  have j : (fun y => s.law b P u y * φ y) =ᵐ[μ]
      fun y => G y * φ y - r * (u y * φ y) := by
    filter_upwards [Mild.combined_eq P (s.theta b) (Sensors.shift P) a.fuel
      (s.gain b P) t,s.law_eq b P t a.box] with y e f
    rw [← f,← e,sub_mul,mul_assoc]
  have i := (a.combined b t c).1
  have k := (a.integrable c).const_mul r
  refine ⟨(i.sub k).congr j.symm,?_⟩
  rw [integral_congr_ae j,integral_sub i k,integral_const_mul]
  rfl

/-- Narrow convergence of the signed physical source, including vacuum cells. -/
theorem CellLimit.law (h : CellLimit P s R v u) :
    Reading v u (fun z => ∫ y, s.law b P z y * φ y ∂μ) := by
  unfold Reading
  simp_rw [fun n => ((h.seq n).law b 0 c).2,(h.limit.law b 0 c).2]
  exact (h.combined b 0 c).sub ((Reading.const _).mul (h.whole c))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
