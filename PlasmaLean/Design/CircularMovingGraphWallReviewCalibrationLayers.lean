/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationVolume

/-! # Signed layers between continuous graphs on the same corrected surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem small_zero (b : Audit.Custom.Normal Ψ i) : Small b (fun _ => 0) :=
  ⟨continuous_const,fun _ _ _ => rfl,fun _ => by simpa using b.pos⟩

theorem body_zero (a : Solid Ψ i P) (b : Audit.Custom.Normal Ψ i) :
    body P b (fun _ => 0) = P := by
  ext x
  by_cases e : x ∈ b.band
  · obtain ⟨r,h,p,rfl⟩ := form e
    exact (on_body (small_zero b) h p).trans (mem_solid a b h p).symm
  exact off_body e

theorem thickness (d : Small b f) (c : Small b g) {z : BoxPoint} (h : z ∈ layer f g) :
    |z.1| < b.width :=
  abs_lt.mpr ⟨(abs_lt.mp (d.bound _)).1.trans h.2.1,h.2.2.trans_lt (abs_lt.mp (c.bound _)).2⟩

theorem layer_at (d : Small b f) (c : Small b g) (hr : |r| < b.width)
    (hp : p ∈ angularOpen) :
    line Ψ i (r,p) ∈ line Ψ i '' layer f g ↔ f p < r ∧ r ≤ g p := by
  refine ⟨?_,fun h => ⟨(r,p),⟨hp,h⟩,rfl⟩⟩
  rintro ⟨⟨s,q⟩,e,z⟩
  obtain ⟨h,j⟩ := unique b (thickness d c e).le hr.le z
  rw [← h,← d.desc q p j,← c.desc q p j]
  exact e.2

theorem layer_inj (d : Small b f) (c : Small b g) : InjOn (line Ψ i) (layer f g) := by
  rintro ⟨r,q⟩ hr ⟨s,p⟩ hs eq
  obtain ⟨e,h⟩ := unique b (thickness d c hr).le (thickness d c hs).le eq
  obtain ⟨m,n,mn⟩ := i.emb.injective q p h
  exact Prod.ext e (Prod.ext (angle_unique hr.1.1 hs.1.1 (n := m) (congrArg Prod.fst mn))
    (angle_unique hr.1.2 hs.1.2 (n := n) (congrArg Prod.snd mn)))

theorem layers (h : RegularMove Ψ) (d : Small b f) (c : Small b g) (P : Set Space) :
    body P b g \ body P b f =ᵐ[volume] line Ψ i '' layer f g := by
  filter_upwards [band_ae h b,graph_ae h d.cont i,graph_ae h c.cont i] with x a y z
  by_cases e : x ∈ b.band
  · obtain ⟨p,u,r,k,rfl⟩ := a e
    rw [graph_on d k.le] at y
    rw [graph_on c k.le] at z
    rw [Set.mem_sdiff,on_body c k.le,on_body d k.le,layer_at d c k u]
    constructor
    · rintro ⟨m,n⟩
      exact ⟨(le_of_not_gt n).lt_of_ne (Ne.symm y),m.le⟩
    exact fun t => ⟨t.2.lt_of_ne z,t.1.not_gt⟩
  rw [Set.mem_sdiff,off_body e,off_body e]
  refine iff_of_false (fun t => t.2 t.1) ?_
  rintro ⟨w,t,rfl⟩
  exact e (line_mem b (thickness d c t).le w.2)

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
