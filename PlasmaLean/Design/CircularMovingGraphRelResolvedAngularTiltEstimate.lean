/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRecursion

/-! # Every mixed jet has subexponential weighted energy -/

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

def Estimate (y : ℕ → ℝ → ℝ → ℝ) (r : ℝ) (j k : ℕ) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (t : ℝ), 0 ≤ t → r^(2*n) * totalEnergy y j k n t ≤ C

theorem Chain.step_energy (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k : ℕ) {D : ℝ} (pd : 0 ≤ D)
    (low : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      (k:ℝ)^2 * (r^(2*n) * spent y j (k-1) n t) ≤ D) :
    Estimate y r j k := by
  obtain ⟨M,m,g⟩ := c.initial_energy p j k
  have pr := p.1
  have qr := sub_pos.mpr p.2
  let A := r^2/(1-r)
  have pa : 0 ≤ A := by unfold A; positivity
  let C := (M+A*D)/(1-r)
  have a : 0 ≤ C := by unfold C; positivity
  have ce : C*(1-r) = M+A*D := div_mul_cancel₀ _ qr.ne'
  refine ⟨C,a,?_⟩
  intro n t u
  induction n with
  | zero =>
    refine ((mul_le_mul_of_nonneg_left (c.first_energy j k u)
      (by positivity : 0 ≤ r^(2*(0:ℕ)))).trans (g 0)).trans ?_
    linarith only [ce,mul_nonneg pa pd,mul_nonneg pr.le a]
  | succ n h =>
    exact (c.recurrence p j k n u).trans ((add_le_add (g _) (add_le_add
      (mul_le_mul_of_nonneg_left h pr.le) (mul_le_mul_of_nonneg_left (low n t u) pa))).trans
      (by linarith only [ce]))

theorem Chain.estimate (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k : ℕ) : Estimate y r j k := by
  have pr := p.1
  induction k with
  | zero => exact c.step_energy p j 0 (D:=0) le_rfl (fun _ _ _ => by simp)
  | succ k h =>
    obtain ⟨D,d,z⟩ := h
    refine c.step_energy p j (k+1) (D:=((k+1:ℕ):ℝ)^2*D) (by positivity) ?_
    intro n t u
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (spent_le y j k n t)
        (by positivity : 0 ≤ r^(2*n))).trans (z n t u)) (sq_nonneg _)

theorem Chain.squares (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      r^(2*n) * slice (square k (jet y j k n)) t ≤ C := by
  obtain ⟨C,pC,h⟩ := c.estimate p j k
  have pr := p.1
  refine ⟨C,pC,fun n t u => le_trans ?_ (h n t u)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (slice_mono (square_cont (c.regular j k n).smooth.continuous k)
    ((c.regular j k n).density_cont k) t (fun _ h => square_density _ _ _ h)).trans
      (le_add_of_nonneg_right (square_cost_nonneg _ _ u))

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
