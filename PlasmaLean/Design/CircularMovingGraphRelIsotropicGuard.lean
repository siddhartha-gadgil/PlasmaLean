/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicMask

/-! # Fuel and support constraints in the collision cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior
open scoped Classical


def reactive : Set Species.Momentum := {y | y.1 ∈ fuels}

theorem reactive_meas : MeasurableSet reactive :=
  (Set.toFinite fuels).measurableSet.preimage measurable_fst

def exterior (Q : ℝ) : Set Species.Momentum := {y | y.2 ∉ closedBall (0:Space) Q}

theorem exterior_meas (Q : ℝ) : MeasurableSet (exterior Q) :=
  (measurableSet_closedBall.compl).preimage measurable_snd

def guardCell (Q M : ℝ) (u : Cell) :=
  restrictor (exterior_meas Q).compl
    (restrictor reactive_meas (clip M u) + restrictor reactive_meas.compl u)

theorem guardCell_ae (Q M : ℝ) (u : Cell) : ∀ᵐ y ∂Species.μ,
    guardCell Q M u y =
      if y.2 ∈ closedBall 0 Q then (if y.1 ∈ fuels then bound M (u y) else u y) else 0 := by
  unfold guardCell
  filter_upwards [restrictor_ae (exterior_meas Q).compl
      (restrictor reactive_meas (clip M u) + restrictor reactive_meas.compl u),
    Lp.coeFn_add (restrictor reactive_meas (clip M u)) (restrictor reactive_meas.compl u),
    restrictor_ae reactive_meas (clip M u), restrictor_ae reactive_meas.compl u,
    clip_ae M u] with y d e f g h
  rw [d]
  by_cases q : y.2 ∈ closedBall 0 Q
  · rw [indicator_of_mem (show y ∈ (exterior Q)ᶜ from not_not.mpr q), ite_eq_left q,
      e,Pi.add_apply,f,g]
    by_cases j : y.1 ∈ fuels
    · rw [indicator_of_mem (show y ∈ reactive from j),indicator_of_notMem
        (show y ∉ reactiveᶜ from not_not.mpr j),ite_eq_left j,add_zero,h,Function.comp_apply]
    rw [indicator_of_notMem (show y ∉ reactive from j),indicator_of_mem
      (show y ∈ reactiveᶜ from j),ite_eq_right j,zero_add]
  rw [indicator_of_notMem (show y ∉ (exterior Q)ᶜ from fun l => l q),ite_eq_right q]

theorem guardCell_lip (Q M : ℝ) : LipschitzWith 1 (guardCell Q M) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [guardCell_ae Q M u,guardCell_ae Q M v,
    Lp.coeFn_sub (guardCell Q M u) (guardCell Q M v),Lp.coeFn_sub u v] with z a b e f
  rw [e,f,Pi.sub_apply,Pi.sub_apply,a,b]
  split_ifs
  · simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using
      (bound_lip M).dist_le_mul (u z) (v z)
  · exact le_rfl
  · simp

variable {u : Cell} {Q M R : ℝ}

theorem guardCell_cap (Q : ℝ) (p : 0 ≤ M) (u : Cell) :
    Ceiling fuels M (guardCell Q M u) := by
  filter_upwards [guardCell_ae Q M u,clip_ae M u,clip_box p u] with z a b c e
  rw [a,ite_eq_left e]
  split
  · rwa [b,Function.comp_apply] at c
  · exact ⟨le_rfl,p⟩

theorem guardCell_box (Q M : ℝ) (h : Box R u) : Box R (guardCell Q M u) := by
  filter_upwards [guardCell_ae Q M u,h] with z a c
  rw [a]
  split_ifs
  · exact ⟨le_max_right _ _,max_le ((min_le_left _ _).trans c.2) (c.1.trans c.2)⟩
  · exact c
  · exact ⟨le_rfl,c.1.trans c.2⟩

theorem guardCell_off (Q M : ℝ) (u : Cell) : confined Q (guardCell Q M u) := by
  filter_upwards [guardCell_ae Q M u] with y h q
  rw [h,ite_eq_right q]

theorem guardCell_fix (c : Ceiling fuels M u) (d : confined Q u) :
    guardCell Q M u = u := by
  apply Lp.ext
  filter_upwards [guardCell_ae Q M u,c,d] with y r g k
  rw [r]
  split_ifs with m n
  · exact (max_eq_left (show 0 ≤ min (u y) M from le_min (g n).1
      ((g n).1.trans (g n).2))).trans (min_eq_left (g n).2)
  · rfl
  · exact (k m).symm

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
