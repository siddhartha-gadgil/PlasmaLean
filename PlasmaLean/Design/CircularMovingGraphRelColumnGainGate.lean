/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainPacked

/-! # Spatial and momentum shifts of each gated daughter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {P : Parameters} {C L : ℝ} {u v : Cell} {out : Outcome}
    {θ : Cell → ℝ}

/-- A gate can also be kept identically open. -/
def ActivationBound (P : Parameters) (C L : ℝ) (θ : Cell → ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u v, Kinetic.Packed P C L u → Kinetic.Packed P C L v →
    θ u ∈ Icc (0:ℝ) 1 ∧ |θ u - θ v| ≤ K * ‖u-v‖

theorem ungated (P : Parameters) (C L : ℝ) : ActivationBound P C L (fun _ => 1) :=
  ⟨0,le_rfl,fun _ _ _ _ => ⟨⟨zero_le_one,le_rfl⟩,by simp⟩⟩

theorem gated (d : Calibrated) (P : Parameters) (L : ℝ) (c : 0 ≤ C) :
    ActivationBound P C L (rawGate d) :=
  Direct.gate d P C L c

def daughter (P : Parameters) (out : Outcome) (θ : Cell → ℝ) (u : Cell) (x : Space) :=
  θ u * Reaction.density P out u x

theorem daughter_int (P : Parameters) (o : Outlet out) (θ : Cell → ℝ) (u : Cell) :
    Integrable (daughter P out θ u) := ((o.regular P u).2.2.finite).const_mul _

theorem ActivationBound.unit (b : ActivationBound P C L θ) (a : Kinetic.Packed P C L u) :
    ‖θ u‖ ≤ 1 := by
  obtain ⟨_,_,h⟩ := b
  exact (Real.norm_of_nonneg (h u u a a).1.1).le.trans (h u u a a).1.2

theorem spatial (o : Outlet out) (m : ActivationBound P C L θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u v : Cell},
      Kinetic.Packed P C L u → Kinetic.Packed P C L v →
        (∫ x, ‖daughter P out θ v x - daughter P out θ u x‖) ≤ K * ‖v-u‖ := by
  obtain ⟨D,d,b⟩ := m
  have j := P.nonneg.2.2.1
  have k := P.nonneg.2.2.2
  refine ⟨2 * P.loss + D * P.rate,by positivity,?_⟩
  intro u v a t
  let F := Reaction.density P out u
  let G := Reaction.density P out v
  have i : Integrable F := (o.regular P u).2.2.finite
  have g : Integrable G := (o.regular P v).2.2.finite
  obtain ⟨n,e⟩ := b v u t a
  have y := (g.sub i).norm
  have z := i.norm.const_mul |θ v - θ u|
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (y.add z) ?_)
  · rw [integral_add' y z,integral_const_mul,add_mul]
    refine add_le_add (o.one P v u) ?_
    rw [mul_right_comm D]
    exact mul_le_mul e (o.mass P u) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  filter_upwards with x
  change ‖θ v * G x - θ u * F x‖ ≤ ‖G x-F x‖ + |θ v-θ u| * ‖F x‖
  rw [show θ v * G x - θ u * F x =
    θ v * (G x-F x) + (θ v-θ u)*F x by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg n.1,Real.norm_eq_abs (θ v - θ u)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) n.2) le_rfl

theorem shifted (o : Outlet out) (m : ActivationBound P C L θ) (h : Kinetic.Packed P C L u)
    (s : Space) :
    (∫ x, ‖daughter P out θ u (x+s) - daughter P out θ u x‖) ≤
      ∫ x, ‖Reaction.density P out u (x+s) - Reaction.density P out u x‖ := by
  have i := (o.regular P u).2.2.finite
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((i.comp_add_right s).sub i).norm
  filter_upwards with x
  rw [daughter,daughter,← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.unit h)

theorem joint_shift (o : Outlet out) (P : Parameters) (θ : Cell → ℝ) (v u : Cell) (s : Space) :
    (∫ x, ‖daughter P out θ v (x+s)-daughter P out θ u x‖) ≤
      (∫ x, ‖daughter P out θ v x - daughter P out θ u x‖) +
        (∫ x, ‖daughter P out θ u (x+s)-daughter P out θ u x‖) := by
  have i := daughter_int P o θ u
  have j := daughter_int P o θ v
  let G := daughter P out θ v
  let F := daughter P out θ u
  rw [← integral_add_right_eq_self (fun x => ‖G x-F x‖) s]
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((((j.sub i).norm).comp_add_right s).add ((i.comp_add_right s).sub i).norm)
    (ae_of_all _ fun x => norm_sub_le_norm_sub_add_norm_sub (G (x+s)) (F (x+s)) (F x)))
  rw [integral_add' ((j.sub i).norm.comp_add_right s) ((i.comp_add_right s).sub i).norm]
  exact le_rfl

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
