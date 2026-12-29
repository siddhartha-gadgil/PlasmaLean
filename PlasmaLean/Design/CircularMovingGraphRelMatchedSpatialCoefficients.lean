/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpatial

/-! # Flatness of the angular density coefficients -/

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

abbrev Gas (Ω : Set Space) := Ω ×ˢ (univ : Set Space)
def argument (d : Data) (y : Space × Space) := (d.scale y.1)⁻¹ • y.2

theorem Regular.number (h : Regular Ω d) (e : Admissible η K d) (m : Mixture) :
    Flat Ω (fun x => m.number (d.scale x) (d.pressure x) (d.stress x)) := by
  have i := h.reciprocal e m.smooth_total (fun l => (m.moments l).total_pos)
  simp only [Mixture.number,Moments.count,div_eq_mul_inv,mul_inv,← inv_pow]
  exact (h.pressure.add h.trace).mul h.region
    ((h.inverse.pow h.region.op 2).mul h.region.op i)

theorem Regular.dipoles (h : Regular Ω d) (e : Admissible η K d) (m : Mixture) (q : ℝ) :
    Flat Ω (fun x => (m.moments (d.scale x)).deuteron q (d.scale x) (d.current x)) ∧
    Flat Ω (fun x => (m.moments (d.scale x)).electron q (d.scale x) (d.current x)) := by
  have i := h.reciprocal e m.smooth_det (fun l => (m.moments l).invertible)
  have u (b : ℝ) : Moderate Ω (fun x =>
      b / (q * d.scale x * (m.moments (d.scale x)).determinant)) := by
    simp only [div_eq_mul_inv,mul_inv]
    exact (Moderate.smooth contDiff_const).mul h.region.op
      (((Moderate.smooth contDiff_const).mul h.region.op h.inverse).mul h.region.op i)
  exact ⟨h.current.smul h.region (u (2*A m.E.law)),
    h.current.smul h.region (u (-A m.D.law))⟩

theorem Regular.scaled (h : Regular Ω d) : Moderate (Gas Ω) (argument d) :=
  (h.inverse.phase h.region).smul h.region.phase.op (Moderate.smooth contDiff_snd)

theorem Regular.deviator (h : Regular Ω d) :
    Flat (Gas Ω) (fun y => tensor weights (axes (d.stress y.1)) (argument d y)) := by
  simp_rw [Matched.deviator]
  have a := h.scaled
  have s := h.operator.phase.apply h.region.phase a
  have n : Moderate (Gas Ω) (fun y => ‖argument d y‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact a.bilinear h.region.phase.op a (innerSL ℝ)
  exact (s.pair h.region.phase a).sub (h.trace.phase.mul h.region.phase n)

theorem Regular.quadratic (h : Regular Ω d) (e : Admissible η K d) (m : Mixture) :
    Flat (Gas Ω) (fun y => tensor ((m.moments (d.scale y.1)).adjust weights (d.scale y.1))
      (axes (d.stress y.1)) (argument d y)) := by
  have i := h.reciprocal e m.smooth_quad (fun l => (m.moments l).quad)
  simp only [Moments.adjusted,div_eq_mul_inv,mul_inv,← inv_pow]
  exact h.deviator.mul h.region.phase
    (((h.inverse.pow h.region.op 2).mul h.region.op i).phase h.region)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
