/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainGate

/-! # Weighted translations on the intrinsic daughter shells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {P : Parameters} {C L : ℝ} {out : Outcome} {θ : Cell → ℝ}

def Annular (out : Outcome) :=
  ∀ (P : Parameters) (u : Cell), ∀ᵐ x, ‖x‖ ∉ Ioo (110000:ℝ) 215000 →
    Reaction.density P out u x = 0

theorem alpha_annular : Annular alpha :=
  fun P u => (birth_annulus P u).mono fun _ h a => (h a).1

theorem neutron_annular : Annular neutron :=
  fun P u => (birth_annulus P u).mono fun _ h a => (h a).2

/-- Away from the shell both translated terms vanish, so the singular
radial factor is harmless even as the weight scale tends to zero. -/
theorem annulus_shift (o : Outlet out) (a : Annular out) (P : Parameters) (θ : Cell → ℝ)
    (u v : Cell) {ε : ℝ} {W : ℝ → ℝ} (h : Variation.Weight ε W)
    {s : Space} (d : ‖s‖ ≤ 1) :
    (∫ x, W ‖x‖ * |daughter P out θ v (x+s) - daughter P out θ u x|) ≤
      ∫ x, ‖daughter P out θ v (x+s) - daughter P out θ u x‖ := by
  have i := ((daughter_int P o θ v).comp_add_right s).sub (daughter_int P o θ u)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (h.nonneg _) (abs_nonneg _)) i.norm
  filter_upwards [a P u,(measurePreserving_add_right volume s).quasiMeasurePreserving.ae
    (a P v)] with x j k
  rw [Pi.sub_apply,Real.norm_eq_abs]
  rcases le_or_gt 1 ‖x‖ with t|t
  · have m : W ‖x‖ ≤ 1 := by
      rcases h with rfl | rfl
      · rw [w,Compensated.w]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ε])
      exact le_rfl
    exact mul_le_of_le_one_left (abs_nonneg _) m
  have l : ‖x+s‖ < 110000 := by linarith [norm_add_le x s]
  rw [daughter,daughter,j (fun e => by linarith [e.1]),k (fun e => l.not_gt e.1),
    mul_zero,mul_zero,sub_zero,abs_zero,mul_zero]

theorem cell_bound (a : ProductChart out) (o : Channel out) (t : Annular out)
    (c : 0 ≤ C) (b : ActivationBound P C L θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε : ℝ} {W : ℝ → ℝ} {u v : Cell} {s : Space},
      Kinetic.Packed P C L u → Kinetic.Packed P C L v →
      Variation.Weight ε W → 0 < η → η ≤ 1 → ‖s‖ ≤ η →
      (∫ x, W ‖x‖ * |daughter P out θ v (x+s)-daughter P out θ u x|) ≤
        K * (‖v-u‖ + η + error η (input u 0) + error η (input u 1)) := by
  have r := outlet_channel o
  obtain ⟨A,g,e⟩ := moving P a o c L
  obtain ⟨D,d,j⟩ := spatial r b
  refine ⟨D+A,add_nonneg d g,?_⟩
  intro η ε W u v s i k h p l y
  refine (annulus_shift r t P θ u v h (y.trans l)).trans
    ((joint_shift r P θ v u s).trans ((add_le_add (j i k)
      ((shifted r b i s).trans (e i p s y))).trans ?_))
  have m := error_nonneg p (input u 0)
  have n := error_nonneg p (input u 1)
  have z : 0 ≤ D * (η + error η (input u 0) + error η (input u 1)) := by positivity
  linarith only [z,mul_nonneg g (norm_nonneg (v-u))]

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
