/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyYoung

/-! # Spatial upper bound for the weighted square equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Energy

open Change.Harmonic

variable {W U N G E : Y → ℝ} {V : Y → Y} {C : Fin 3 → Y → ℝ}
    {α R B M Q : ℝ} {A : Set Y}

theorem cost_integral (p : 0 < α) (r : 0 ≤ R) (w : 0 ≤ B)
    (a : ∀ x, 0 ≤ W x) (h : ∀ x, W x ≤ B)
    (u : ∀ x, ‖U x‖ ≤ M) (q : ∀ x, ‖G x‖ ≤ Q)
    (s : ∀ x, W x ≠ 0 → x ∈ A ∧ 0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R ∧ N x = α/‖x.2‖^3)
    (k : IsCompact A) (i : Integrable W)
    (j : Integrable (squareSpace W U N G E V C)) (d : Integrable (dissipation α W U))
    (t : Integrable (fun x => fderiv ℝ W x (V x)*U x^2))
    (g : IntegrableOn (penalty M B R α E C) A) :
    (∫ x, squareSpace W U N G E V C x) + (∫ x, dissipation α W U x) ≤
      (∫ x, fderiv ℝ W x (V x)*U x^2) + 2*M*Q*(∫ x, W x) +
        ∫ x in A, penalty M B R α E C x := by
  have e := g.integrable_indicator k.measurableSet
  rw [← integral_add j d,← integral_const_mul,← integral_add t (i.const_mul _),
    ← integral_indicator k.measurableSet]
  erw [← integral_add (t.add (i.const_mul (2*M*Q))) e]
  exact integral_mono (j.add d) ((t.add (i.const_mul (2*M*Q))).add e)
    (fun x => cost_point p r w x (a x) (h x) (u x) (q x) (s x))

theorem mass_bound (a : ∀ x, 0 ≤ W x) (u : ∀ x, ‖U x‖ ≤ M)
    (i : Integrable W) (j : Integrable (fun x => W x * U x ^ 2)) :
    (∫ x, W x * U x ^ 2) ≤ M^2 * ∫ x, W x := by
  rw [← integral_const_mul]
  apply integral_mono j (i.const_mul _)
  intro x
  have q := pow_le_pow_left₀ (norm_nonneg _) (u x) 2
  rw [Real.norm_eq_abs,sq_abs] at q
  exact (mul_le_mul_of_nonneg_left q (a x)).trans_eq (mul_comm _ _)

theorem mass_int (a : Continuous W) (k : HasCompactSupport W) (c : Continuous U) :
    Integrable (fun x => W x * U x ^ 2) :=
  (a.mul (c.pow 2)).integrable_of_hasCompactSupport k.mul_right

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
