/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstruction

/-! # Local supporting quadratics at arbitrary outer boundary patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D U W : Set Space} {z X : Space} {M R k δ : ℝ}

/-- An exterior ball produces a supporting quadratic peaking near any
boundary point. No smoothness or convexity of the support is required. -/
theorem contact (d : IsCompact D) (o : IsOpen U) {a : Space}
    (b : a ∈ frontier D) (u : a ∈ U) :
    ∃ z ∈ D ∩ U, ∃ X : Space, X ≠ 0 ∧ ∀ x ∈ D,
      2 * ⟪X,x-z⟫ ≤ ‖x-z‖^2 := by
  rw [frontier_eq_closure_inter_closure,d.isClosed.closure_eq] at b
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o _ u
  obtain ⟨y,hy,l⟩ := Metric.mem_closure_iff.mp b.2 (r/2) (half_pos p)
  obtain ⟨z,hz,m⟩ := d.exists_isMinOn ⟨a,b.1⟩
    (show ContinuousOn (fun x => dist y x) D by fun_prop)
  have f : z ∈ U := by
    apply s
    rw [mem_ball]
    have h : dist y z ≤ dist y a := m b.1
    have j := dist_triangle z y a
    rw [dist_comm z y] at j
    rw [dist_comm a y] at l
    linarith
  refine ⟨z,⟨hz,f⟩,y-z,sub_ne_zero.mpr (fun e => hy (e.symm ▸ hz)),?_⟩
  intro x hx
  have w : ‖y-z‖ ≤ ‖y-x‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact m hx
  have e := norm_sub_sq_real (y-z) (x-z)
  rw [sub_sub_sub_cancel_right] at e
  linarith only [e,pow_le_pow_left₀ (norm_nonneg _) w 2]

/-- Restricting the radius controls the derivative loss from the
quadratic term against every vector in the flux bound. -/
theorem local_radius (o : IsOpen U) (u : z ∈ U) (m : 0 ≤ M) (p : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ closedBall z R ⊆ U ∧ 2 * R * M ≤ δ / 2 := by
  obtain ⟨r,j,s⟩ := Metric.isOpen_iff.mp o _ u
  let R := min (r/2) (δ/(4*(M+1)))
  have h : 0 < R := by unfold R; positivity
  refine ⟨R,h,(closedBall_subset_ball ((min_le_left _ _).trans_lt
    (half_lt_self j))).trans s,?_⟩
  have k : R * (4*(M+1)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith

/-- The derivative of the supporting quadratic retains a positive floor
on this small ball, including for nonradial or anisotropic flux. -/
theorem quadratic_gain (p : 2 * R * M ≤ δ / 2) {x J : Space}
    (v : x ∈ closedBall z R) (m : ‖J‖ ≤ M) (l : δ ≤ ⟪X,J⟫) :
    δ/2 ≤ ⟪X,J⟫ - 2 * ⟪x-z,J⟫ := by
  rw [mem_closedBall,dist_eq_norm] at v
  have j := le_trans (le_abs_self ⟪x-z,J⟫)
    ((norm_inner_le_norm (𝕜:=ℝ) (x-z) J).trans
      (mul_le_mul v m (norm_nonneg _) ((norm_nonneg _).trans v)))
  linarith only [p,j,l]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
