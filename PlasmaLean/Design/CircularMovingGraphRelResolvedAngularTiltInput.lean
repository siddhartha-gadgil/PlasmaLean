/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltEnergy

/-! # Input estimate for the angular energy recursion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real

theorem tilted_square {r z : ℝ} (p : r ∈ Ioo (0:ℝ) 1) (h : z ∈ Icc (-1:ℝ) 1)
    (a b : ℝ) : (z*a+b)^2 ≤ r⁻¹ * a^2 + (1-r)⁻¹ * b^2 := by
  have pr := p.1
  have qr := sub_pos.mpr p.2
  have m : (z*a+b)^2 ≤ r⁻¹ * (z*a)^2 + (1-r)⁻¹ * b^2 := by
    field_simp
    nlinarith only [sq_nonneg ((1-r)*(z*a)-r*b)]
  have j : (z*a)^2 ≤ a^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h.1,h.2])
  exact m.trans (add_le_add_left (mul_le_mul_of_nonneg_left j (by positivity)) _)

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem Chain.source_estimate (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k n : ℕ) (s : ℝ) {z : ℝ} (h : z ∈ Icc (-1:ℝ) 1) :
    square k (source k (jet y j k (n+1))) s z ≤
      r⁻¹ * square k (dt (jet y j k n)) s z +
      ((1-r)⁻¹ * (k:ℝ)^2) * square (k-1) (dt (jet y j (k-1) n)) s z := by
  let a := dt (jet y j k n) s z
  let b := dt (jet y j (k-1) n) s z
  have d : source k (jet y j k (n+1)) s z = z*a + k*b := by
    unfold source a b
    rw [c.equation]
    ring
  have m : weight k z ≤ weight (k-1) z := by
    cases k with
    | zero => exact le_rfl
    | succ l => exact weight_mono l h
  have e := weight_pos k h
  have q := sub_pos.mpr p.2
  unfold square
  rw [d]
  apply (mul_le_mul_of_nonneg_left (tilted_square p h a (k*b)) (by positivity :
     0 ≤ exp (2*s) * weight k z)).trans
  have f := mul_le_mul_of_nonneg_left m (by positivity :
    0 ≤ (1-r)⁻¹ * (k:ℝ)^2 * exp (2*s) * b^2)
  change _ ≤ r⁻¹ * (exp (2*s) * weight k z * a^2) +
    ((1-r)⁻¹ * (k:ℝ)^2) * (exp (2*s) * weight (k-1) z * b^2)
  linarith only [f]

theorem Chain.source_cost (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k n : ℕ) {t : ℝ} (u : 0 ≤ t) :
    cost (square k (source k (jet y j k (n+1)))) t ≤
      r⁻¹ * cost (square k (dt (jet y j k n))) t +
      ((1-r)⁻¹ * (k:ℝ)^2) * cost (square (k-1) (dt (jet y j (k-1) n))) t := by
  have a := square_cont ((c.regular j k (n+1)).source_cont k) k
  have b : Continuous (Function.uncurry (fun s z =>
      r⁻¹ * square k (dt (jet y j k n)) s z)) :=
    continuous_const.mul (square_cont (c.regular j k n).t.smooth.continuous k)
  have e : Continuous (Function.uncurry (fun s z =>
      ((1-r)⁻¹ * (k:ℝ)^2) * square (k-1) (dt (jet y j (k-1) n)) s z)) :=
    continuous_const.mul (square_cont (c.regular j (k-1) n).t.smooth.continuous (k-1))
  rw [← cost_mul,← cost_mul _ ((1-r)⁻¹ * (k:ℝ)^2),← cost_add b e]
  refine cost_mono a ?_ u (fun s _ hz => c.source_estimate p j k n s hz)
  exact b.add e

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
