/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeMargin

/-! # Interior causal probes for arbitrary cut geometry -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


/-- A margin of four mollifier scales leaves the full weight. On and
outside the lateral cone the weight is identically zero. -/
theorem approx (D : Set Space) (a b : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ f : ℝ × Space → ℝ, Probe D a b f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧
      (∀ z, margin D b z ≤ 0 → f z = 0) ∧ (∀ z, 4*δ < margin D b z → f z = 1) := by
  let g (z) := min (max ((margin D b z - 2*δ)/δ) 0) 1
  let r := δ/(1+SI.light)
  have pr : 0 < r := div_pos p (by linarith [light_pos])
  have c : Continuous g := ((((continuous_margin D b).sub continuous_const).div_const _).max
    continuous_const).min continuous_const
  have l : Growing g := by
    intro x y e
    exact min_le_min (max_le_max (div_le_div_of_nonneg_right
      (sub_le_sub (margin_grows D b x y e) le_rfl) p.le) le_rfl) le_rfl
  obtain ⟨f,s,m,u,h⟩ := l.mollify c
    (fun _ => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩) pr
  have low (z) (e : margin D b z < δ) : f z = 0 := by
    have zero (y) (w : y ∈ ball z r) : g y = 0 := by
      have t : margin D b y - 2*δ ≤ 0 :=
        by linarith only [e,margin_close D b y z (mem_ball.mp w)]
      unfold g
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg t p.le),
        min_eq_left zero_le_one]
    rw [h z (fun y w => (zero y w).trans (zero z (mem_ball_self pr)).symm),zero z (mem_ball_self pr)]
  have inside : tsupport f ⊆ {z | δ ≤ margin D b z} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_margin D b))
    exact fun x hx => le_of_not_gt (fun j => hx (low x j))
  have cover (t : ℝ) (ht : t ∈ Icc a b) (k : ℝ × Space → ℝ)
      (sk : Function.support k ⊆ tsupport f) : tsupport (slice k t) ⊆ D := by
    have i : tsupport (slice k t) ⊆ {x | δ ≤ margin D b (t,x)} := by
      apply closure_minimal _ (isClosed_le continuous_const ((continuous_margin D b).comp
        (continuous_const.prodMk continuous_id)))
      intro x hx
      exact inside (sk (show (t,x) ∈ Function.support k from hx))
    exact fun x hx => safe_sub D ht.2 (show x ∈ safe D b t from p.trans_le (i hx))
  refine ⟨f,⟨s,fun t ht => cover t ht f (subset_tsupport _),
    fun t ht => cover t ht (clock f) ?_,m.derivative s⟩,u,
    fun z k => low z (k.trans_lt p),?_⟩
  · intro z hz
    by_contra n
    exact hz (by rw [clock,fderiv_of_notMem_tsupport ℝ n]; rfl)
  intro z e
  have one (y) (w : y ∈ ball z r) : g y = 1 := by
    have t : 1 ≤ (margin D b y - 2*δ)/δ := (one_le_div p).mpr
      (by linarith only [e,margin_close D b (δ:=δ) z y (by rw [dist_comm]; exact mem_ball.mp w)])
    exact min_eq_right (t.trans (le_max_left _ _))
  rw [h z (fun y w => (one y w).trans (one z (mem_ball_self pr)).symm),one z (mem_ball_self pr)]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
