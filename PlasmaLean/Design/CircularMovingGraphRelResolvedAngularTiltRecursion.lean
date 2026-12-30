/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltStart

/-! # Weighted energy recursion without any loss of radius -/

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

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

def spent (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (t : ℝ) :=
  cost (square k (dt (jet y j k n))) t

def totalEnergy (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (t : ℝ) :=
  slice (density k (jet y j k n)) t + spent y j k n t

theorem spent_le (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (t : ℝ) :
    spent y j k n t ≤ totalEnergy y j k n t :=
  le_add_of_nonneg_left (density_nonneg ..)

theorem Chain.first_energy (c : Chain y) (j k : ℕ) {t : ℝ} (u : 0 ≤ t) :
    totalEnergy y j k 0 t ≤ slice (density k (jet y j k 0)) 0 := by
  have h := (c.regular j k 0).energy k u
  have g : cost (square k (source k (jet y j k 0))) t = 0 := by
    simp [cost,slice,square,source,c.free]
  rw [g,add_zero] at h
  exact h

theorem Chain.recurrence (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k n : ℕ) {t : ℝ} (u : 0 ≤ t) :
    r^(2*(n+1)) * totalEnergy y j k (n+1) t ≤
      r^(2*(n+1)) * slice (density k (jet y j k (n+1))) 0 +
      (r * (r^(2*n) * totalEnergy y j k n t) +
        (r^2 / (1-r)) * ((k:ℝ)^2 * (r^(2*n) * spent y j (k-1) n t))) := by
  have pr := p.1
  have h := ((c.regular j k (n+1)).energy k u).trans
    (add_le_add_right (c.source_cost p j k n u) _)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r^(2*(n+1)))).trans ?_
  rw [mul_add]
  apply add_le_add_right
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spent_le y j k n t) (by positivity : 0 ≤ r^(2*n))) pr.le) _)
  refine le_of_eq ?_
  unfold spent
  rw [mul_add 2 n, pow_add]
  field_simp

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
