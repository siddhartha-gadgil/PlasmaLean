/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorSelection
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorResponse

/-! # Initial kinetic agreement on one-sided balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Column GraphMetric.PlanarCap Rel.Kernel

variable {a : Preparation} {c : ℝ} {x : Zone a c 1} {y : Zone a c 0.9}
    {I O : Set Space} {M : Space} {J : ℝ} {b : ℕ → Space} {f : ℕ → Total}

theorem initial_agreement (lim : Tendsto (fun n => ∫ z in ball M J ×ˢ univ,
      ‖f n (GraphMetric.PlanarCap.shifted (b n) z) - particles x y 1 I O z‖^2 ∂ν)
        atTop (𝓝 0))
    {Y : Pulse.Exterior.Profile} (eq : ∀ z : Species.Phase, z.1 ∈ ball M J →
      particles x y 1 I O z = value Y 0 z.2) :
    Tendsto (fun n => phaseDistance (b n) M J (f n) Y 0) atTop (𝓝 0) := by
  apply lim.congr
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z hz
  rw [eq z hz.1]

theorem start_value {N : ℝ} {u : Zone a c N} (p : Inventory u) (m : Species.Momentum) :
    distribution u N m = value p.profile 0 m := by
  have ct : Continuous (value p.profile 0) := p.joint.comp (continuous_const.prodMk continuous_id)
  have j := p.cell_ae 0
  rw [p.origin 0] at j
  exact congrFun (Measure.eq_of_ae_eq ((seedCell_ae _).symm.trans j) (plasmaSeed u 0).cont ct) m

theorem inner_start (p : Inventory x) (inside : ball M J ⊆ I) (z : Species.Phase)
    (h : z.1 ∈ ball M J) :
    particles x y 1 I O z = value p.profile 0 z.2 := by
  rw [particles,ite_eq_left (inside h)]
  exact start_value p _

theorem middle_start (p : Inventory y) (out : Disjoint (ball M J) I)
    (inside : ball M J ⊆ O) (z : Species.Phase) (h : z.1 ∈ ball M J) :
    particles x y 1 I O z = value p.profile 0 z.2 := by
  rw [particles,ite_eq_right (disjoint_left.mp out h),ite_eq_left (inside h),one_mul]
  exact start_value p _

theorem vacuum_start (out : Disjoint (ball M J) I) (out' : Disjoint (ball M J) O)
    (z : Species.Phase) (h : z.1 ∈ ball M J) :
    particles x y 1 I O z = value 0 0 z.2 := by
  rw [particles,ite_eq_right (disjoint_left.mp out h),ite_eq_right (disjoint_left.mp out' h)]
  rfl

theorem plane_local {n w : Space} (unit : ‖n‖ = 1) (h : J < |⟪n,w+M⟫|) :
    LocalSide (insidePlane n w) M J := by
  have b (z) (hz : z ∈ ball M J) : |⟪n,w+z⟫ - ⟪n,w+M⟫| < J := by
    rw [← inner_sub_right,add_sub_add_left_eq_sub]
    apply lt_of_le_of_lt (abs_real_inner_le_norm ..)
    rwa [unit,one_mul,← dist_eq_norm]
  rcases le_total 0 ⟪n,w+M⟫ with m|m
  · rw [abs_of_nonneg m] at h
    left
    intro z hz
    change 0 < ⟪n,w+z⟫
    linarith [(abs_lt.mp (b z hz)).1]
  rw [abs_of_nonpos m] at h
  right
  apply disjoint_left.mpr
  intro z hz j
  change 0 < ⟪n,w+z⟫ at j
  linarith [(abs_lt.mp (b z hz)).2]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
