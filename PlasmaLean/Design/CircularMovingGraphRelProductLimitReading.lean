/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCell

/-! # Convergence of windowed sensor measurements -/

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

/-- One scalar reading of a sequence of phase cells and its limiting cell. -/
def Reading (v : ℕ → Mild.Cell) (u : Mild.Cell) (F : Mild.Cell → ℝ) :=
  Tendsto (fun n => F (v n)) atTop (𝓝 (F u))

variable {v : ℕ → Mild.Cell} {u : Mild.Cell} {F G : Mild.Cell → ℝ}

namespace Reading

/-- A constant reading is unchanged along the sequence. -/
theorem const (a : ℝ) : Reading v u (fun _ => a) := tendsto_const_nhds

/-- Continuous scalar postprocessing of a convergent quantity. -/
theorem map (h : Reading v u F) {f : ℝ → ℝ} (c : Continuous f) :
    Reading v u (fun w => f (F w)) := (c.tendsto _).comp h

/-- Sums of readings converge. -/
theorem add (h : Reading v u F) (k : Reading v u G) :
    Reading v u (fun w => F w + G w) := Tendsto.add h k

/-- Differences of readings converge. -/
theorem sub (h : Reading v u F) (k : Reading v u G) :
    Reading v u (fun w => F w - G w) := Tendsto.sub h k

/-- Products of readings converge. -/
theorem mul (h : Reading v u F) (k : Reading v u G) :
    Reading v u (fun w => F w * G w) := Tendsto.mul h k

/-- Division is used only for denominators known to stay positive. -/
theorem div (h : Reading v u F) (k : Reading v u G) (e : G u ≠ 0) :
    Reading v u (fun w => F w / G w) := Tendsto.div h k e

/-- The smooth switch is continuous, including at both thresholds. -/
theorem smooth (h : Reading v u F) :
    Reading v u (fun w => smoothTransition (F w)) := h.map smoothTransition.continuous

/-- A uniformly saturated density converges as well. -/
theorem sat (h : Reading v u F) (M : ℝ) :
    Reading v u (fun w => saturate M (F w)) := by
  have m := (h.sub (const M)).smooth
  exact (h.mul ((const 1).sub m)).add ((const (M+1)).mul m)

end Reading

variable {P : Parameters} {R : ℝ} {s : Sensors} (h : CellLimit P s R v u)

namespace CellLimit

include h

/-- The clipped count is exactly a continuous observation on the actual cells. -/
theorem count {w : Rel.Transfer.Window} (c : Continuous w.χ) (m : w.M = s.v.M) (i : Fin 6) :
    Reading v u (w.number i) := by
  unfold Reading Window.number
  simp_rw [m,fun n => (h.seq n).box.fix,h.limit.box.fix]
  exact h.slot i c

/-- A continuous test of any species multiplied by a continuous input window. -/
theorem sample {w : Rel.Transfer.Window} (c : Continuous w.χ)
    (i : Fin 6) {φ : Space → ℝ} (a : Continuous φ) :
    Reading v u (fun z => ∫ x, w.χ x * z (i,x) * φ x) := by
  unfold Reading
  simp_rw [fun x (y : ℝ) => mul_right_comm (w.χ x) y (φ x)]
  exact h.slot i (c.mul a)

/-- The common phase box removes clipping on all sampled moments. -/
theorem weighted {w : Rel.Transfer.Window} (c : Continuous w.χ) (m : w.M = s.v.M)
    (i : Fin 6) {φ : Space → ℝ} (a : Continuous φ) :
    Reading v u (w.weighted i φ) := by
  unfold Reading Window.weighted
  simp_rw [m,fun n => (h.seq n).box.fix,h.limit.box.fix]
  exact h.sample c i a

/-- All changes in a reset test are linear combinations of sampled
quantities with fixed output-profile moments. -/
theorem change {w : Rel.Transfer.Window} (c : Continuous w.χ) (m : w.M = s.v.M)
    {a k : ℝ} (p : Profile a k) (i j : Fin 6) (φ : Flight.Species.Momentum → ℝ)
    (f : ∀ l, Continuous (fun x => φ (l,x))) :
    Reading v u (fun z => w.changeMoment p i j z φ) :=
  ((h.count c m i).mul (Reading.const _)).sub (h.sample c i (f i))

end CellLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
