/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfMultiplier

/-! # From smooth intrinsic tests to uniformly priced first-order multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

/-- Intrinsic negative-half-order test bound on C∞ periodic potentials.
The field U is expressed in the labels and includes the area density. -/
def Tests (f : Label) (U : Plane → Plane) (E : ℝ) : Prop :=
  ∀ w : Label, ContDiff ℝ ∞ w → Periodic w →
    WallL2.response U f w ^ 2 ≤ E * halfCost (loadCoeff w)

/-- A common inequality for intrinsic tests and for closed tests in a collar.
The constant is selected before choosing the C¹ multiplier. -/
def Price (f : Label) (U : Plane → Plane) (E : ℝ) : Prop :=
  ∀ (r : Label) (M : ℝ), C1 r M → ∀ (S : Finset FaceMode) (a : Mode),
    WallL2.response U f (r * RealPoly S a) ^ 2 ≤ E * M ^ 2 * modeMass S a

theorem extend (h : Square f) (cu : Continuous U)
    (test : ∀ (r : Label) (M : ℝ), ContDiff ℝ ∞ r → Periodic r → Bound r M →
      ∀ (S : Finset FaceMode) (a : Mode),
      WallL2.response U f (r * RealPoly S a) ^ 2 ≤ E * M ^ 2 * modeMass S a) :
    Price f U E := by
  rintro r M ⟨cr,pr,b⟩ S a
  let δ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g d p close using fun n : ℕ => approximate cr pr (δ n) (by unfold δ; positivity)
  have more {Z : Type} [NormedAddCommGroup Z] (a b : Z) :
      ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    rw [norm_sub_rev]
    simpa using norm_add_le a (b-a)
  have bd (n : ℕ) : Bound (g n) (M+δ n) := fun q hq =>
    ⟨(more _ _).trans (add_le_add (b q hq).1 (close n q).1),
      (more _ _).trans (add_le_add (b q hq).2 (close n q).2)⟩
  have dl (n : ℕ) : δ n ≤ 1 :=
    (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have left := (response_limit h cu cr (facePoly_real_smooth S a)
    (fun n => (d n).of_le (by simp)) lim dl close).pow 2
  have right := (((lim.const_add M).pow 2).const_mul E).mul_const (modeMass S a)
  rw [add_zero] at right
  exact le_of_tendsto_of_tendsto left right (Eventually.of_forall fun n =>
    test (g n) _ (d n) (p n) (bd n) S a)

theorem Tests.price (h : Square f) (cu : Continuous U) (en : 0 ≤ E)
    (test : Tests f U E) : Price f U (5*E) := by
  apply extend h cu
  intro r M cr pr b S a
  have z := test (r * RealPoly S a) (cr.mul (facePoly_real_smooth S a))
    (per_product pr (facePoly_real_periodic _ _))
  refine (z.trans (mul_le_mul_of_nonneg_left (multiplier
    ⟨cr.of_le (by simp),pr,b⟩ S a).2 en)).trans_eq ?_
  ring

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
