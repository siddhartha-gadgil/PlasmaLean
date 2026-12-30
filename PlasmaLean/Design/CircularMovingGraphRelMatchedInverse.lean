/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpatialTotal

/-! # Differentiating moderate reciprocal and relative factors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

variable {a b : E → ℝ}

theorem Jet.mul {n : ℕ} (o : IsOpen Ω) (h : Jet Ω n a) (k : Jet Ω n b) :
    Jet Ω n (fun x => a x * b x) :=
  h.bilinear o k (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Jet.sub {n : ℕ} (o : IsOpen Ω) (h : Jet Ω n a) (k : Jet Ω n b) :
    Jet Ω n (fun x => a x - b x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    h.add o (((Moderate.smooth (contDiff_const (c:=(-1:ℝ)))) n).mul o k)

theorem Moderate.sub (o : IsOpen Ω) (h : Moderate Ω a) (k : Moderate Ω b) :
    Moderate Ω (fun x => a x - b x) := fun n => (h n).sub o (k n)

theorem Moderate.inv (o : IsOpen Ω) (h : Moderate Ω a) (p : ∀ x ∈ Ω, a x ≠ 0)
    (b : Growth Ω (fun x => (a x)⁻¹)) :
    Moderate Ω (fun x => (a x)⁻¹) := by
  intro n
  induction n with
  | zero => exact b
  | succ n ih =>
    refine ⟨b,fun x hx => (h.diff x hx).inv (p x hx),?_⟩
    intro v
    have t := ((Moderate.smooth (contDiff_const (c:=(-1:ℝ)))) n).mul o (ih.mul o ih)
    apply (t.mul o (h.derive v n)).congr o
    intro x hx
    dsimp only
    erw [((hasDerivAt_inv (p x hx)).comp_hasFDerivAt x (h.diff x hx).hasFDerivAt).fderiv]
    simp [sq, mul_inv_rev]

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
