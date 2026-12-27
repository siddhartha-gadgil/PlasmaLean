/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainShell

/-! # The integrated budget of the two fuel changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {η ε C L : ℝ} {V : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
    {U : ℝ → Cell}

def budget (η : ℝ) (F : Fin 6 → Y → ℝ) (U : ℝ → Cell) (s z : ℝ) :=
  beta z * (‖U (z+s) - U z‖ + η + errors η (F 0) z + errors η (F 1) z)

private theorem one_fuel {D : ℝ} (d : (∫ h, cost η h) ≤ D)
    (f : Direct.Data L C U F) (m : ∀ i, Variation.Weight ε (V i))
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) (i : Fin 6) :
    Integrable (fun z => beta z * errors η (F i) z) ∧
    (∫ z, beta z * errors η (F i) z) ≤
      D * Variation.loss L * Variation.slope * η * Variation.total η V F := by
  obtain ⟨j,b⟩ := errors_integrated (f.slot i) (m i) p q l
  have k : 0 ≤ D := (integral_nonneg (cost_nonneg p)).trans d
  have h := Variation.A_nonneg (m i) p (F i)
  have e := Variation.loss_pos L
  have r := Variation.slope_pos
  refine ⟨j,b.trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right d (by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Variation.component m p F i) (mul_pos r p).le) e.le)
    k).trans_eq (by ring)

theorem budget_bound (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε C : ℝ} {V : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
      {U : ℝ → Cell} {s : ℝ}, Direct.Data L C U F → (∀ i, Variation.Weight ε (V i)) →
      0 < η → η ≤ ε → ε ≤ 1 → ‖s‖ ≤ η →
      Integrable (budget η F U s) ∧
      (∫ z, budget η F U s z) ≤ K * η * (1+Variation.total η V F) := by
  obtain ⟨D,d,b⟩ := cost_mass
  have c : 0 ≤ ∫ z, beta z := integral_nonneg fun _ => (beta_pos _).le
  have r := Variation.slope_pos
  have a := Variation.loss_pos L
  let R := (1+L^2) * Variation.slope + 2 * D * Variation.loss L * Variation.slope
  have u : 0 ≤ R := by unfold R; positivity
  refine ⟨R+(∫ z, beta z),add_nonneg u c,?_⟩
  intro η ε C V F U s f h p q l hs
  obtain ⟨w,t⟩ := f.normal h p q l s hs
  obtain ⟨y,i⟩ := one_fuel (b η p) f h p q l 0
  obtain ⟨z,j⟩ := one_fuel (b η p) f h p q l 1
  let G := fun x => beta x * ‖U (x+s)-U x‖
  let H := fun x => beta x * η
  let E := fun i x => beta x * errors η (F i) x
  have eq : budget η F U s = G + H + E 0 + E 1 := by
    funext x
    simp only [budget,G,H,E,mul_add,Pi.add_apply]
  have g : Integrable G := w
  have k : Integrable H := beta_integrable.mul_const _
  have m : Integrable (E 0) := y
  have n : Integrable (E 1) := z
  rw [eq]
  refine ⟨((g.add k).add m).add n,?_⟩
  rw [integral_add' ((g.add k).add m) n,integral_add' (g.add k) m,integral_add' g k]
  have v : (∫ x, H x) = (∫ x, beta x) * η := integral_mul_const _ _
  refine (add_le_add (add_le_add (add_le_add t v.le) i) j).trans ?_
  have o := Variation.total_nonneg h p F
  have t : 0 ≤ R * η + (∫ z, beta z) * η * Variation.total η V F := by positivity
  change (1+L^2) * Variation.slope * η * Variation.total η V F + _ + _ + _ ≤ _
  unfold R at t ⊢
  linear_combination t

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
