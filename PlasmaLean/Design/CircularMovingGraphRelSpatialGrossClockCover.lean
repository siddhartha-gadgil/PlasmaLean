/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockGlobal

/-! # Cutting off an increasing function away from measured matter -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {f k : ℝ × Space → ℝ}

theorem times_probe (q : Probe D a b k) (c : ContDiff ℝ ∞ f) (m : Growing f)
    (fk : ∀ z, 0 ≤ f z) (pk : ∀ z, 0 ≤ k z) :
    Probe D a b (fun z => k z * f z) := by
  have p (z : ℝ × Space) (v : ℝ × Space) :
      fderiv ℝ (fun u => k u * f u) z v =
        k z * fderiv ℝ f z v + f z * fderiv ℝ k z v := by
    change fderiv ℝ (k*f) z v = _
    rw [fderiv_mul (q.regular.differentiable (by simp) z) (c.differentiable (by simp) z)]
    rfl
  refine ⟨q.regular.mul c,fun t ht => tsupport_mul_subset_left.trans (q.inside _ ht),?_,?_⟩
  · intro t ht
    have eq : Gross.Cone.slice (Gross.Cone.clock (fun z => k z * f z)) t =
        (fun x => Gross.Cone.slice k t x * Gross.Cone.slice (Gross.Cone.clock f) t x) +
        (fun x => Gross.Cone.slice f t x * Gross.Cone.slice (Gross.Cone.clock k) t x) := by
      ext x
      exact p (t,x) (1,0)
    rw [eq]
    unfold tsupport
    apply (closure_mono (Function.support_add _ _)).trans
    rw [closure_union]
    exact union_subset
      (tsupport_mul_subset_left.trans (q.inside _ ht))
      (tsupport_mul_subset_right.trans (q.rate _ ht))
  intro z r v j
  rw [p]
  exact add_nonneg (mul_nonneg (pk _) (m.derivative c _ _ _ j))
    (mul_nonneg (fk _) (q.direction _ _ _ j))

theorem cover (d : Regular D) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ B : Set Space, Regular B ∧ ∃ k : ℝ × Space → ℝ,
    Probe B a b k ∧ (∀ z, 0 ≤ k z) ∧ (∀ t ∈ Icc a b, ∀ x ∈ D, k (t,x) = 1) := by
  obtain ⟨r,p,l⟩ := d.bd.subset_ball_lt 0 (0:Space)
  let R := r + 10*SI.light + 5
  have pr : 0 < R := by unfold R; linarith [light_pos]
  let B := ball (0:Space) R
  obtain ⟨k,h,q,_,one⟩ := approx B a b zero_lt_one
  refine ⟨B,regular_ball _ pr.le,k,h,fun z => (q z).1,?_⟩
  intro t ht x hx
  have n : Bᶜ.Nonempty := by
    by_contra! e
    have w : B = univ := by simpa using e
    exact NormedSpace.unbounded_univ ℝ Space (w ▸ (show Bornology.IsBounded B from isBounded_ball))
  obtain ⟨z,hz,e⟩ := isOpen_ball.isClosed_compl.exists_infDist_eq_dist n x
  have v : R ≤ dist z (0:Space) := not_lt.mp (fun g => hz (mem_ball.mpr g))
  apply one
  change 4*1 < infDist x Bᶜ - SI.light*(b-t)
  rw [e]
  have j := mul_le_mul_of_nonneg_left (show b-t ≤ 10 by linarith [ha.1,ht.1,hb.2]) light_pos.le
  unfold R at v
  linarith only [j,v,mem_ball.mp (l hx),dist_triangle z x 0,dist_comm x z]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
