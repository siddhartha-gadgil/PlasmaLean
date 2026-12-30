/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalComparison

/-! # The controller excess crosses zero exactly once on the whole physical vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

theorem Tracks.sub {m n δ : ℝ} {F X Y G Z W : ℝ → ℝ}
    (e : Tracks m n δ F X Y) (f : Tracks m n δ G Z W) :
    Tracks m n (2*δ) (fun t => F t-G t) (fun t => X t-Z t) (fun t => Y t-W t) := by
  refine ⟨by rw [e.start,f.start,sub_zero],by rw [e.first,f.first,sub_zero],
    by rw [e.second,f.second,sub_zero],e.regular.sub f.regular,?_⟩
  intro s t i j l
  have a := abs_le.mp (e.inc i j l)
  have b := abs_le.mp (f.inc i j l)
  exact abs_le.mpr ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩

theorem reversal {a : Preparation} {c m n : ℝ} {F : ℝ → ℝ}
    (x : Zone a c 1) (y : Zone a c 0.9) (p : 0 < m) (q : 0 ≤ n)
    (h : Tracks m n (2*(0.000001*(m+n))) F x.control.excessHeat y.control.excessHeat) :
    Control.Crosses F := by
  apply Control.crosses_of_fall h.regular
  · intro t ht
    have e := h.prefix (show t ∈ Retain.I from ⟨ht.1.le,ht.2.trans (by norm_num)⟩)
    linarith only [(abs_le.mp e).1,mul_lt_mul_of_pos_left (x.excess_early ht) p,
      mul_le_mul_of_nonneg_left (y.excess_early ht).le q,mul_pos p ht.1,mul_nonneg q ht.1.le]
  · have e := h.prefix (show (8:ℝ) ∈ Retain.I by norm_num [Retain.I])
    linarith only [(abs_le.mp e).2,mul_lt_mul_of_pos_left x.excess_eight p,
      mul_le_mul_of_nonneg_left y.excess_eight.le q,p,q]
  · intro s i t j lt
    have l : Icc (3:ℝ) 10 ⊆ Retain.I := Icc_subset_Icc_left (by norm_num)
    have e := h.inc (l i) (l j) lt.le
    linarith only [(abs_le.mp e).2,mul_le_mul_of_nonneg_left (x.excess_decay i j lt.le) p.le,
      mul_le_mul_of_nonneg_left (y.excess_decay i j lt.le) q,mul_pos p (sub_pos.mpr lt),
      mul_nonneg q (sub_nonneg.mpr lt.le)]

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

theorem full_crossing (e : Comparison r) : Control.Crosses (signal r (vessel d (SI.light*Λ))) := by
  have p := mul_pos light_pos e.positive
  exact reversal x y (core_pos d p) (shell_nonneg d p) (Tracks.sub e.exhaust e.conversion)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
