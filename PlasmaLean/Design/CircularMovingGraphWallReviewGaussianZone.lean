/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianFlat

/-! # Smooth normal coordinates throughout a common compact collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {d : ℝ}

structure Zone (i : CurvedFace) (N : Set Space) (d : ℝ) : Prop where
  pos : 0 < d
  subset : i.tube '' cellBand d ⊆ N
  separate : ∀ r s : ℝ, |r| < 2*d → |s| < 2*d → ∀ p q,
    i.tube (r,p) = i.tube (s,q) → r = s ∧ i.toTestFace.map p = i.toTestFace.map q
  inverse : ∀ x ∈ i.tube '' cellBand d, ∃ D : Space → BoxPoint, AnalyticAt ℝ D x ∧
    ∀ᶠ y in 𝓝 x, |(D y).1| < 2*d ∧ i.tube (D y) = y
  bulk : ∃ A : ℝ, 0 < A ∧ ∀ P : Space → ℝ, Continuous P → (∀ x, 0 ≤ P x) →
    (∫ x in i.tube '' cellBand d, P x) ≤ A * ∫ p in cellBand d, P (i.tube p)
  grad : ∃ B : ℝ, 0 < B ∧ ∀ p ∈ cellBand d, ∀ f : Space → ℝ, ContDiff ℝ 1 f →
    ‖_root_.gradient f (i.tube p)‖^2 ≤ B * angularDensity (f ∘ i.tube) p

theorem zone (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N) :
    ∃ δ > (0:ℝ), ∀ d ∈ Ioc (0:ℝ) δ, Zone i N d := by
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  obtain ⟨b,A,pb,pA,bulk⟩ := i.band_bulk
  obtain ⟨c,B,pc,pB,grad⟩ := i.tube_gradient
  let V := {x : Space | ∃ D : Space → BoxPoint, AnalyticAt ℝ D x ∧
    ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y}
  have near : range i.toTestFace.map ⊆ interior V := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
    have base : D (i.toTestFace.map q) = (0,q) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using left.self_of_nhds
    have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
      an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x ax hx
    exact ⟨D,ax,hx⟩
  obtain ⟨s,ps,t⟩ := i.small_strip (op.inter isOpen_interior) (subset_inter sub near)
  refine ⟨min s (min a (min b c))/2,by positivity,?_⟩
  rintro d ⟨pd,hd⟩
  have ds : 2*d ≤ min s (min a (min b c)) := by linarith
  obtain ⟨ds,da,db,dc⟩ := (show 2*d ≤ s ∧ 2*d ≤ a ∧ 2*d ≤ b ∧ 2*d ≤ c by
    simpa only [le_min_iff] using ds)
  have p : d < 2*d := by linarith
  refine ⟨pd,?_,fun r u j k => sep r u (j.trans_le da) (k.trans_le da),?_,
    ⟨A,pA,bulk d pd (p.trans_le db) _ (Subset.refl _)⟩,⟨B,pB,?_⟩⟩
  · rintro _ ⟨⟨r,q⟩,h,rfl⟩
    exact (t r ((abs_le.mpr h.1).trans (p.le.trans ds)) q).1
  · rintro _ ⟨⟨r,q⟩,h,rfl⟩
    have sm := (abs_le.mpr h.1).trans_lt p
    obtain ⟨D,an,v⟩ := (show i.tube (r,q) ∈ V from
      interior_subset (t r (sm.le.trans ds) q).2)
    obtain ⟨e,g⟩ := v.self_of_nhds
    have u := (sep _ _ e (sm.trans_le da) _ q g).1
    exact ⟨D,an,(an.continuousAt.fst.abs.eventually
      (gt_mem_nhds (by change |(D (i.tube (r,q))).1| < 2*d; rw [u]; exact sm))).and (v.mono fun _ z => z.2)⟩
  · rintro ⟨r,q⟩ h
    exact grad r (((abs_le.mpr h.1).trans_lt p).trans_le dc) q h.2

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
