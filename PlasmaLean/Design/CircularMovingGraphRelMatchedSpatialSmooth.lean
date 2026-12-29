/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpatialCoefficients

/-! # Joint smoothness of the physical launch through the vacuum edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
  {Ω : Set Space} {q η K : ℝ}
variable {d : Data}

def launch (q : ℝ) (d : Data) (p : Flight.Species.Phase) :=
  ((calibrated z).profile q (d.scale p.1) (d.pressure p.1)
    (d.current p.1) (d.stress p.1)).val p.2

theorem Regular.angular (h : Regular Ω d) (e : Admissible η K d) (m : Mixture)
    {A : Space → Space} (a : Flat Ω A) :
    Flat (Gas Ω) (fun y =>
      shape (m.number (d.scale y.1) (d.pressure y.1) (d.stress y.1))
        (A y.1) ((m.moments (d.scale y.1)).adjust weights (d.scale y.1))
        (axes (d.stress y.1)) (argument d y)) :=
  ((h.number e m).phase.add (a.phase.pair h.region.phase h.scaled)).add (h.quadratic e m)

theorem Regular.species (h : Regular Ω d) (e : Admissible η K d) (m : Mixture)
    {A : Space → Space} (a : Flat Ω A) {μ : Measure Space} (F : Packet μ)
    (c : ContDiff ℝ ∞ F.f) (w : ℝ) :
    Flat (Gas Ω) (fun y =>
      Layer.density F w (d.scale y.1) (m.number (d.scale y.1) (d.pressure y.1) (d.stress y.1))
        (A y.1) ((m.moments (d.scale y.1)).adjust weights (d.scale y.1))
        (axes (d.stress y.1)) y.2) := by
  have g : Moderate (Gas Ω) (fun y => w / d.scale y.1 ^ 3) := by
    simp only [div_eq_mul_inv,← inv_pow]
    exact (Moderate.smooth contDiff_const).mul h.region.phase.op
      ((h.inverse.pow h.region.op 3).phase h.region)
  exact (h.angular e m a).smul h.region.phase
    (g.mul h.region.phase.op (h.spectrum c F.k))

theorem smooth_launch (q : ℝ) (h : Regular Ω d) (e : Admissible η K d) (i : Fin 6) :
    Flat (Gas Ω) (fun y => launch z q d (y.1,i,y.2)) := by
  let m := calibrated z
  obtain ⟨a,b⟩ := h.dipoles e m q
  have f : Flat Ω (fun _ => (0:Space)) := ⟨contDiff_const,fun _ _ => rfl⟩
  have g : Flat (Gas Ω) (fun _ => (0:ℝ)) := ⟨contDiff_const,fun _ _ => rfl⟩
  fin_cases i
  · exact h.species e m a m.D.packet (contDiff_const.mul (smooth_packets z 0)) (1/2)
  · exact h.species e m f m.T.packet (contDiff_const.mul (smooth_packets z 1)) (1/2)
  · exact h.species e m b m.E.packet (contDiff_const.mul (smooth_packets z 2)) 1
  all_goals exact g

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
