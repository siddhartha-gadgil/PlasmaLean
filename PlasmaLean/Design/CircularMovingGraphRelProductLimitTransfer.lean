/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitTest

/-! # Transfer and positive source under narrow convergence -/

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

/-- The signed transfer integral reduces to the three changes of observables.
No assumption of non-vanishing electron density enters. -/
theorem StoppedCell.transfer (a : StoppedCell P s R u) :
    Integrable (fun y => (s.gain b P t u - Sensors.shift P • u : Mild.Cell) y * φ y) μ ∧
    integralTest φ (s.gain b P t u - Sensors.shift P • u) =
      (s.alphaRate b).val t u * s.w.changeMoment b.ash 4 3 u φ +
      (s.coldRate b P).val t u * s.v.changeMoment b.low 2 2 u φ +
      (s.hotRate b).val t u * s.v.changeMoment b.high 2 2 u φ :=
  s.w.net_test s.v b (s.alphaRate b) (s.coldRate b P) (s.hotRate b) t a.fast a.box φ c

/-- Narrow limit of both electron thermalizations and alpha slowing together. -/
theorem CellLimit.transfer (h : CellLimit P s R v u) :
    Reading v u (fun z => integralTest φ (s.gain b P t z - Sensors.shift P • z)) := by
  unfold Reading
  simp_rw [fun n => ((h.seq n).transfer b t c).2,(h.limit.transfer b t c).2]
  exact (((h.alphaRate b t).mul (h.change h.fast s.shared b.ash 4 3 φ c)).add
    ((h.coldRate b t).mul (h.change h.outer rfl b.low 2 2 φ c))).add
    ((h.hotRate b t).mul (h.change h.outer rfl b.high 2 2 φ c))

/-- Adding back the auxiliary shift recovers the positive gain integral. -/
theorem StoppedCell.gain (a : StoppedCell P s R u) :
    Integrable (fun y => s.gain b P t u y * φ y) μ ∧
    integralTest φ (s.gain b P t u) =
      integralTest φ (s.gain b P t u - Sensors.shift P • u) +
      Sensors.shift P * integralTest φ u := by
  obtain ⟨i,e⟩ := integralTest_smul (a.integrable c) (Sensors.shift P)
  simpa only [sub_add_cancel,e] using integralTest_add (a.transfer b t c).1 i

/-- Convergence of the transfer gain used by the positive mild solver. -/
theorem CellLimit.gain (h : CellLimit P s R v u) :
    Reading v u (fun z => integralTest φ (s.gain b P t z)) := by
  unfold Reading
  simp_rw [fun n => ((h.seq n).gain b t c).2,(h.limit.gain b t c).2]
  exact (h.transfer b t c).add ((Reading.const _).mul (h.whole c))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
