/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalContained

/-! # No boundary flux in the electron and ash energy balance -/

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

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

theorem carriers_zero : carriers 0 = 0 := by
  have e (i : Fin 6) :
      (∫ p, (0:Cell) (i,p) * shellK (masses i) p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with p
    simp
  rw [carriers,e 2,e 3,add_zero]

theorem pair_off (pl : 0 < Λ) (ht : t ∈ Retain.I) :
    ∀ᵐ z, z ∉ wallSourceRegion d.v Λ →
      stock r t z = 0 ∧ input r t z = 0 ∧ flow r t z = 0 := by
  have i : collar d.v (SI.light*Λ) (SI.light*13) ⊆ wallSourceRegion d.v Λ := by
    rw [wallSourceRegion,← closure_scale (mul_pos light_pos pl)]
    exact cthickening_subset_of_subset _ (union_subset (frontier_subset_closure.trans
      (closure_mono (preimage_mono (subset_closure.trans d.v.nested)))) frontier_subset_closure)
  filter_upwards [Net.off r ht,r.collar_cells ht] with z f g e
  specialize f (mt (@i z) e)
  have h : r.phase t z = 0 := (g e).1
  have a := (Distributed.cells r).nonneg
  rw [stock_eq,input_eq,h,carriers_zero,mul_zero,
    (Operation.deposit_meter (P:=P) (L:=L) d.a.p a).vacuum,
    (Operation.radiation_meter (P:=P) (L:=L) d.a.p a).vacuum,
    (Operation.extracted_meter (P:=P) (L:=L) d.a.p a).vacuum]
  simp only [work,flow,Pi.add_apply,SI.System.work,(f 2).1,(f 3).1,(f 2).2,(f 3).2,
    inner_zero_right,mul_zero,sub_zero,add_zero,and_self]

theorem vessel_open (d : Device τ b) (D : ℝ) : IsOpen (vessel d D) :=
  d.wall.wall.op.preimage (show Continuous (Dilation.back D) by unfold Dilation.back; fun_prop)

theorem pair_balance : ∃ M, Balance (vessel d (SI.light*Λ)) 10 M (stock r) (input r) (flow r) := by
  obtain ⟨_,a⟩ := r.system.energy 2
  obtain ⟨_,b⟩ := r.system.energy 3
  exact ⟨_,Balance.add (vessel_open d _).measurableSet a b⟩

theorem chamber_balance (pl : 0 < Λ) (sep : WallSeparated d.v d.W Λ) (ht : t ∈ Retain.I) :
    scale * carrierChange r (vessel d (SI.light*Λ)) t =
      -(∫ u in (0:ℝ)..t, ∫ z in vessel d (SI.light*Λ), input r u z) := by
  have sub : wallSourceRegion d.v Λ ⊆ vessel d (SI.light*Λ) := by
    intro z h
    by_contra k
    have e := sep z h z k
    rw [dist_self] at e
    exact (mul_pos light_pos (show (0:ℝ) < 10 by norm_num)).not_ge e.le
  obtain ⟨_,a⟩ := pair_balance r
  have j := contained a (vessel_open d _) (Distributed.region_compact pl) sub
    (fun _ => pair_off r pl) (show (0:ℝ) ∈ Retain.I by norm_num [Retain.I]) ht
  simp only [stock_eq,MeteredRun.phase,integral_const_mul] at j
  rw [carrierChange,mul_sub,← j,neg_sub]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
